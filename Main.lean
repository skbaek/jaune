import Jaune.Transaction
import Jaune.PrecompileInput
import Jaune.FixtureException
import Jaune.ChainStore
import Jaune.FixtureTransition
import Jaune.BLSGuards
import Jaune.T8n
import Jaune.Adapter.IO
import Jaune.Run.RunBlockChecked

open Jaune



----------------- JSON DECODING HELPERS ------------------

-- The bulk of this section -- every `Lean.Json.toIo*` reader, `toAcct`,
-- `toWorld`, and the two `find` accessors -- now lives in `Jaune/T8n.lean`,
-- which this module imports. It moved there rather than being copied when the
-- transition-tool frontend needed to decode the same `alloc` shape: a second
-- `toWorld` would be a second definition of what a pre-state is. Only the
-- three declarations below are still fixture-runner-only.

/-- Strip a mandatory `0x` prefix, or fail. This lives in the harness rather
than `Jaune/Basic.lean` because it is fixture-JSON syntax handling, not
library semantics, and its optional result is a parse channel that has no
business inside the semantic import closure. -/
def Option.remove0x (s : String) : Option String :=
  match s.toList with
  | '0' :: 'x' :: cs => return String.ofList cs
  | _ => .none

def Lean.Json.toString? : Lean.Json → Option String
  | .str s => some s
  | _ => none

def Lean.Json.toU256? (j : Json) : Option U256 := do
  let x ← toString? j >>= .remove0x
  Hex.toU256? x

/-- A JSON quantity field as a `UInt64`, when present and readable.

`Bytes.toQuantityB64?` rather than `Bytes.toUInt64?`: fixture quantities are
written minimally, so a small slot number is a one-byte string, and the
exact-width decoder would reject it. Over-long input is still refused rather
than truncated. -/
def Lean.Json.toUInt64? (j : Json) : Option UInt64 := do
  let x ← toString? j >>= .remove0x
  let bytes ← Hex.toBytes x
  Bytes.toQuantityUInt64? bytes

private inductive FixtureExpectationError where
  | unsupportedField | multipleApplicable | nonString

private def FixtureExpectationError.tag : FixtureExpectationError → String
  | .unsupportedField => "unsupported_field"
  | .multipleApplicable => "multiple_applicable"
  | .nonString => "non_string"

private def FixtureExpectationError.detail : FixtureExpectationError → String
  | .unsupportedField => "unsupported expectation field: exceptions"
  | .multipleApplicable => "multiple applicable expectation fields"
  | .nonString => "selected expectation field must be a JSON string"

private structure FixtureExpectationSelection where
  caseNetwork : String
  fields : List (String × Lean.Json)
  applicable : List (String × Lean.Json)
  selected : Option (String × Lean.Json) := none
  selectionError : Option FixtureExpectationError := none

/-- Select by the original case label, never the CLI filter or a block's active
fork. Foreign suffixes are provenance only. Applicable fields have no precedence:
even equal alternatives conflict. Presence and JSON null remain distinct. -/
private def readFixtureExpectation (caseNetwork : String) (j : Lean.Json) :
    FixtureExpectationSelection :=
  let fields := match j with
    | .obj obj => obj.toArray.toList.filter fun (key, _) =>
      key.startsWith "expectException" || key == "exceptions"
    | _ => []
  let applicable := fields.filter fun (key, _) =>
    key == "expectException" || key == "expectExceptionALL" ||
      key == ("expectException" ++ caseNetwork)
  let base : FixtureExpectationSelection := { caseNetwork, fields, applicable }
  if fields.any (fun entry => entry.1 == "exceptions") then
    { base with selectionError := some .unsupportedField }
  else match applicable with
    | [] => base
    | [(key, value)] =>
      let selected := { base with selected := some (key, value) }
      match value with
      | .str _ => selected
      | _ => { selected with selectionError := some .nonString }
    | _ => { base with selectionError := some .multipleApplicable }

private def readFixtureBlock (caseNetwork : String) (j : Lean.Json) :
    IO (FixtureExpectationSelection × Bytes) := do
  let selected := readFixtureExpectation caseNetwork j
  if let some error := selected.selectionError then
    .throw s!"error : expectation field format error ({error.tag}): {error.detail}"
  let rlp ← j.find "rlp" >>= Lean.Json.toIOBytes
  pure ⟨selected, rlp⟩

/-- The block-level access list a Glamsterdam fixture publishes beside an
Amsterdam block (`rlp_decoded.blockAccessList`, or `blockAccessList` on a
hand-authored block), read in its published order with no sorting and no
deduplication: the refinement in `refineBlockAccessListRejection` needs the
list exactly as delivered. The JSON prints its keys in an order that is not
the RLP field order, so the structure is rebuilt field by field. -/
def Lean.Json.toIoBlockAccessList (j : Lean.Json) : IO BlockAccessList := do
  let accounts ← j.toIOList
  accounts.mapM fun acc => do
    let indexOf (c : Lean.Json) : IO Nat :=
      (c.find "blockAccessIndex" >>= Lean.Json.toIOQuantityUInt64 "blockAccessIndex")
        <&> UInt64.toNat
    let address ← acc.find "address" >>= Lean.Json.toIOAddress
    let storageChanges ← (acc.find "storageChanges" >>= Lean.Json.toIOList) >>=
      List.mapM fun sc => do
        let slot ← sc.find "slot" >>= Lean.Json.toIOQuantityU256 "slot"
        let changes ← (sc.find "slotChanges" >>= Lean.Json.toIOList) >>= List.mapM fun c => do
          let i ← indexOf c
          let v ← c.find "postValue" >>= Lean.Json.toIOQuantityU256 "postValue"
          pure (i, v)
        pure (slot, changes)
    let storageReads ← (acc.find "storageReads" >>= Lean.Json.toIOList) >>=
      List.mapM (Lean.Json.toIOQuantityU256 "storageReads")
    let balanceChanges ← (acc.find "balanceChanges" >>= Lean.Json.toIOList) >>=
      List.mapM fun c => do
        let i ← indexOf c
        let v ← c.find "postBalance" >>= Lean.Json.toIOQuantityU256 "postBalance"
        pure (i, v)
    let nonceChanges ← (acc.find "nonceChanges" >>= Lean.Json.toIOList) >>=
      List.mapM fun c => do
        let i ← indexOf c
        let n ← c.find "postNonce" >>= Lean.Json.toIOQuantityUInt64 "postNonce"
        pure (i, n)
    let codeChanges ← (acc.find "codeChanges" >>= Lean.Json.toIOList) >>=
      List.mapM fun c => do
        let i ← indexOf c
        let code ← c.find "newCode" >>= Lean.Json.toIOBytes
        pure (i, code.toByteArray)
    pure { address := address, storageChanges := storageChanges, storageReads := storageReads, balanceChanges := balanceChanges, nonceChanges := nonceChanges, codeChanges := codeChanges }

/-- Refine a consensus `blockAccessListHash` rejection with the list the fixture
publishes (goal C, fixed decision 9).

Consensus sees one thing: the hash of the list it built differs from the
header's `blockAccessListHash`, because an Amsterdam block carries only the
hash. The corpus names three reasons, and the fixture's published list -- a
verification aid, not part of the block -- is what tells them apart, so the
runner, which alone has it, does the telling:

- the header's hash is **not** the published list's hash: the header commits to
  something else, and the consensus identity `INVALID_BAL_HASH` stands;
- it is, and the published list's canonical re-arrangement
  (`BlockAccessList.canonicalise`) hashes to the computed list: the content is
  right and only the form is wrong -- `INCORRECT_BLOCK_FORMAT`;
- it is, and the content differs -- `INVALID_BLOCK_ACCESS_LIST`.

A block without a published list keeps its consensus identity. Classification
reads the typed rejection and the decoded header, never a rendered message. -/
def refineBlockAccessListRejection (blockJson : Lean.Json) (blockRlp : Bytes) :
    BlockRejection → IO BlockRejection
  | .block (.blockAccessListHash computed detail) => do
    let published? := blockJson.find? "blockAccessList" <|>
      (blockJson.find? "rlp_decoded" >>= Lean.Json.find? "blockAccessList")
    match published? with
    | none => pure (.block (.blockAccessListHash computed detail))
    | some listJson =>
      let published ← listJson.toIoBlockAccessList
      let header ← match rlpToBlockTyped blockRlp with
        | .ok ⟨block, _⟩ => pure block.header
        | .error reason =>
          .throw s!"error : block RLP undecodable while refining a block access \
            list rejection: {reason.render}"
      let publishedHash := published.hash
      if header.blockAccessListHash ≠ some publishedHash then
        pure (.block (.blockAccessListHash computed detail))
      else if published.toCanonical.hash = computed then
        pure (.block (.blockAccessListFormat (.text
          s!"published block access list ({published.length} entries) has the computed \
             content {computed} in a non-canonical arrangement, hash {publishedHash}")))
      else
        pure (.block (.blockAccessListContent (.text
          s!"published block access list hash = {publishedHash} (header-consistent) ≠ \
             computed block access list hash = {computed}")))
  | rejection => pure rejection

/-- Read an optional fixture field: `none` when absent, a read failure when
present but malformed. -/
def Lean.Json.findIo? {α : Type} (json : Lean.Json) (key : String)
    (read : Lean.Json → IO α) : IO (Option α) :=
  match json.find? key with
  | none => pure none
  | some v => some <$> read v

def Lean.Json.toHeader (json : Lean.Json) : IO Header := do
  let parentHash ← json.find "parentHash" >>= Lean.Json.toIOU256
  let ommersHash ← json.find "uncleHash" >>= Lean.Json.toIOU256
  let coinbase ← json.find "coinbase" >>= Lean.Json.toIOAddress
  let stateRoot ← json.find "stateRoot" >>= Lean.Json.toIOU256
  let txsRoot ← json.find "transactionsTrie" >>= Lean.Json.toIOU256
  let receiptRoot ← json.find "receiptTrie" >>= Lean.Json.toIOU256
  let bloom ← json.find "bloom" >>= Lean.Json.toIOBytes
  let difficulty ← (json.find "difficulty" >>= Lean.Json.toIOBytes) <&> Bytes.toNat
  let number ← (json.find "number" >>= Lean.Json.toIOBytes) <&> Bytes.toNat
  let gasLimit ← (json.find "gasLimit" >>= Lean.Json.toIOBytes) <&> Bytes.toNat
  let gasUsed ← (json.find "gasUsed" >>= Lean.Json.toIOBytes) <&> Bytes.toNat
  let timestamp ← (json.find "timestamp" >>= Lean.Json.toIOBytes) <&> Bytes.toNat
  let extraData ← json.find "extraData" >>= Lean.Json.toIOBytes
  let prevRandao ← json.find "mixHash" >>= Lean.Json.toIOU256
  let nonce ← json.find "nonce" >>= Lean.Json.toIOUInt64
  -- The fork-dependent fields: absent in a fixture whose fork does not define
  -- them, present otherwise, and read exactly when present.
  let baseFeePerGas ←
    json.findIo? "baseFeePerGas" fun v => Bytes.toNat <$> v.toIOBytes
  let withdrawalsRoot ← json.findIo? "withdrawalsRoot" Lean.Json.toIOU256
  let blobGasUsed ←
    json.findIo? "blobGasUsed" fun v => Bytes.toNat <$> v.toIOBytes
  let excessBlobGas ←
    json.findIo? "excessBlobGas" fun v => Bytes.toNat <$> v.toIOBytes
  let parentBeaconBlockRoot ←
    json.findIo? "parentBeaconBlockRoot" Lean.Json.toIOU256
  let requestsHash := (json.find? "requestsHash" >>= Lean.Json.toU256?)
  -- The two Amsterdam header fields, read exactly as `requestsHash` is: absent
  -- in a fixture whose fork does not define them, present otherwise. Reading
  -- them is not running them -- an Amsterdam case is refused before this point
  -- -- but a header this runner parses must be the header the fixture wrote,
  -- and silently dropping two fields would make every such header re-encode to
  -- a different hash.
  let blockAccessListHash :=
    (json.find? "blockAccessListHash" >>= Lean.Json.toU256?)
  let slotNumber := (json.find? "slotNumber" >>= Lean.Json.toUInt64?)
  .ok {
    parentHash := parentHash
    ommersHash := ommersHash
    coinbase := coinbase
    stateRoot := stateRoot
    transactionsRoot := txsRoot
    receiptsRoot := receiptRoot
    logsBloom := bloom
    difficulty := difficulty
    number := number
    gasLimit := gasLimit
    gasUsed := gasUsed
    timestamp := timestamp
    extraData := extraData
    prevRandao := prevRandao
    nonce := nonce
    baseFeePerGas := baseFeePerGas
    withdrawalsRoot := withdrawalsRoot
    blobGasUsed := blobGasUsed
    excessBlobGas := excessBlobGas
    parentBeaconBlockRoot := parentBeaconBlockRoot
    requestsHash := requestsHash
    blockAccessListHash := blockAccessListHash
    slotNumber := slotNumber
  }

/-! ## The rule-data printer

`jaune --rules <fork>` prints one `ForkRules` record as JSON, so that
`scripts/check-fork-constants.sh` can compare what this build carries against
what `scripts/gen-fork-constants.py` extracted from the pinned
`execution-specs` revision. Neither side reads the other: the extractor reads
upstream and this reads the record, and the gate is the only place they meet.

The layout is **flat, keyed by dotted field path** rather than nested. A
comparison over dotted keys is exact key-by-key, its diff names the field that
moved rather than "the records differ", and the key *set* is itself checkable
-- which is what lets the gate refuse a `ForkRules` field that no one has
classified. -/

/-- A 20-byte address as `0x` and forty lowercase hex digits.

Written here rather than reused from `Adr.toHex`, which pads and cases for
human display: this string is compared byte-for-byte against a generator's
output, so its shape is part of the gate and is pinned by a `#guard`. -/
def Address.toGateHex (a : Address) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (fuel n : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel + 1 => go fuel (n / 16) (digits[n % 16]! :: acc)
  "0x" ++ String.ofList (go 40 a.toNat [])

#guard Address.toGateHex (0x00000961Ef480Eb55e80D19ad83579A64c007002 : Address)
  = "0x00000961ef480eb55e80d19ad83579a64c007002"
#guard Address.toGateHex (0 : Address)
  = "0x0000000000000000000000000000000000000000"
#guard Address.toGateHex (0x01 : Address)
  = "0x0000000000000000000000000000000000000001"

private def jNat (n : Nat) : Lean.Json := Lean.toJson n

private def jOptNat : Option Nat → Lean.Json
  | none => .null
  | some n => jNat n

/-- A mainnet activation criterion as the constants gate compares it: a
timestamp as a bare number (the row's shape since D13), a block number as
`{"block": n}`, and no activation as `null`. -/
def criterionGateJson : Option ForkCriterion → Lean.Json
  | none => .null
  | some (.byTimestamp t) => jNat t
  | some (.byBlock n) => Lean.Json.mkObj [("block", jNat n)]

/-- The criterion at which `mainnetChainConfig` activates `f`, if it does. -/
def mainnetCriterion? (f : Fork) : Option ForkCriterion :=
  (mainnetChainConfig.activations.find? (·.fork == f)).map (·.criterion)

/-- One rule record as the flat JSON the constants gate compares.

One row is not a field of the record: `mainnetActivation` is the criterion at
which `mainnetChainConfig` activates this record's fork on mainnet
(`criterionGateJson`), or `null` when the schedule names no such activation. It is printed here because the
pinned specification carries the same fact per fork as `FORK_CRITERIA`, and
D13 of the Amsterdam programme says the constants gate compares the two: the
day the pin's criterion for a fork becomes `ByTimestamp`, this row disagrees
with `null` and the gate names the missing `mainnet<Fork>Timestamp`. Reading
the schedule rather than a constant keeps the printer honest about what the
build actually activates. -/
def ForkRules.toGateJson (r : ForkRules) : Lean.Json :=
  Lean.Json.mkObj [
    ("mainnetActivation",
      criterionGateJson (mainnetCriterion? r.fork)),
    ("blob.target", jNat r.blob.target),
    ("blob.max", jNat r.blob.max),
    ("blob.baseFeeUpdateFraction", jNat r.blob.baseFeeUpdateFraction),
    ("blob.reserveBaseCost", jOptNat r.blob.reserveBaseCost),
    ("code.maxCodeSize", jNat r.code.maxCodeSize),
    ("code.maxInitCodeSize", jNat r.code.maxInitCodeSize),
    ("tx.maxGas", jOptNat r.tx.maxGas),
    ("tx.maxTotalGas", jOptNat r.tx.maxTotalGas),
    ("tx.maxBlobCount", jOptNat r.tx.maxBlobCount),
    ("block.maxRlpSize", jOptNat r.block.maxRlpSize),
    ("modexp.maxLength", jOptNat r.modexp.maxLength),
    ("modexp.flatComplexity", jOptNat r.modexp.flatComplexity),
    ("modexp.complexityCoeff", jNat r.modexp.complexityCoefficient),
    ("modexp.iterationCoeff", jNat r.modexp.iterationCoefficient),
    ("modexp.gasDivisor", jNat r.modexp.gasDivisor),
    ("modexp.minGas", jNat r.modexp.minGas),
    ("op.clz", Lean.Json.bool r.opcodes.clz),
    ("op.slotnum", Lean.Json.bool r.opcodes.slotnum),
    ("op.stackAccess", Lean.Json.bool r.opcodes.stackAccess),
    ("op.shifts", Lean.Json.bool r.opcodes.shifts),
    ("op.extCodeHash", Lean.Json.bool r.opcodes.extcodehash),
    ("op.create2", Lean.Json.bool r.opcodes.create2),
    ("op.chainId", Lean.Json.bool r.opcodes.chainId),
    ("op.selfBalance", Lean.Json.bool r.opcodes.selfBalance),
    ("op.baseFee", Lean.Json.bool r.opcodes.baseFee),
    ("op.push0", Lean.Json.bool r.opcodes.push0),
    ("op.transient", Lean.Json.bool r.opcodes.transient),
    ("op.mcopy", Lean.Json.bool r.opcodes.mcopy),
    ("op.blobHash", Lean.Json.bool r.opcodes.blobHash),
    ("op.blobBaseFee", Lean.Json.bool r.opcodes.blobBaseFee),
    ("precompiles",
      Lean.Json.arr ((r.precompiles.map (fun a => jNat a.toNat)).toArray)),
    ("gas.coldAccountAccess", jNat r.gas.coldAccountAccess),
    ("gas.callValue", jNat r.gas.callValue),
    ("gas.createAccess", jNat r.gas.createAccess),
    ("gas.storageClearRefund", jNat r.gas.sstoreClearsSchedule),
    ("gas.txBase", jNat r.gas.txBase),
    ("gas.txAccessListAddress", jNat r.gas.txAccessListAddress),
    ("gas.txAccessListStorageKey", jNat r.gas.txAccessListStorageKey),
    ("gas.floorTokenCost", jNat r.gas.floorTokenCost),
    ("gas.perAuthIntrinsic", jNat r.gas.perAuthorizationIntrinsic),
    ("gas.codeReadSurcharge", jNat r.gas.codeReadSurcharge),
    -- EIP-8037's state-gas dimension. One key per field, `null` on a fork
    -- that meters in one dimension, exactly as `blob.reserveBaseCost` is
    -- `null` before EIP-7918: a comparison over dotted keys stays key-by-key
    -- and its diff names the number that moved. `stateGas.present` is the
    -- switch itself, so a fork acquiring or losing the dimension is one
    -- unambiguous row rather than ten simultaneous nulls.
    ("stateGas.present", Lean.Json.bool r.stateGas.isSome),
    ("stateGas.costPerStateByte",
      jOptNat (r.stateGas.map StateGasRules.costPerStateByte)),
    ("stateGas.stateBytesPerNewAccount",
      jOptNat (r.stateGas.map StateGasRules.stateBytesPerNewAccount)),
    ("stateGas.stateBytesPerStorageSet",
      jOptNat (r.stateGas.map StateGasRules.stateBytesPerStorageSet)),
    ("stateGas.stateBytesPerAuthBase",
      jOptNat (r.stateGas.map StateGasRules.stateBytesPerAuthBase)),
    ("stateGas.storageWrite",
      jOptNat (r.stateGas.map StateGasRules.storageWrite)),
    ("stateGas.accountWrite",
      jOptNat (r.stateGas.map StateGasRules.accountWrite)),
    ("stateGas.txValueCost",
      jOptNat (r.stateGas.map StateGasRules.txValueCost)),
    ("stateGas.accessListAddressFloorTokens",
      jOptNat (r.stateGas.map StateGasRules.accessListAddressFloorTokens)),
    ("stateGas.accessListStorageKeyFloorTokens",
      jOptNat (r.stateGas.map StateGasRules.accessListStorageKeyFloorTokens)),
    ("stateGas.systemMaxSstoresPerCall",
      jOptNat (r.stateGas.map StateGasRules.systemMaxSstoresPerCall)),
    ("header.blockAccessListHash", Lean.Json.bool r.header.blockAccessListHash),
    ("header.slotNumber", Lean.Json.bool r.header.slotNumber),
    ("header.baseFee", Lean.Json.bool r.header.baseFee),
    ("header.withdrawalsRoot", Lean.Json.bool r.header.withdrawalsRoot),
    ("header.blobGas", Lean.Json.bool r.header.blobGas),
    ("header.parentBeaconBlockRoot", Lean.Json.bool r.header.parentBeaconBlockRoot),
    ("header.requestsHash", Lean.Json.bool r.header.requestsHash),
    -- EIP-7928's block-level access-list rules, under the same `present` +
    -- per-field `null` convention as `stateGas`.
    ("bal.present", Lean.Json.bool r.blockAccessListRules.isSome),
    ("bal.itemCost", jOptNat (r.blockAccessListRules.map BlockAccessListRules.itemCost)),
    -- The Byzantium..Cancun extension (goal U1). Flat access prices print
    -- under the same `present` + per-field `null` convention as `stateGas`:
    -- under EIP-2929 pricing there are no flat prices to print.
    ("access.shape",
      Lean.Json.str (match r.access with
        | .flat _ => "flat" | .eip2929 => "eip2929")),
    ("access.balance",
      jOptNat (match r.access with | .flat g => some g.balance | _ => none)),
    ("access.extCode",
      jOptNat (match r.access with | .flat g => some g.extcodesizeAndExtcodecopy | _ => none)),
    ("access.extCodeHash",
      jOptNat (match r.access with | .flat g => some g.extcodehash | _ => none)),
    ("access.sload",
      jOptNat (match r.access with | .flat g => some g.sload | _ => none)),
    ("access.call",
      jOptNat (match r.access with | .flat g => some g.call | _ => none)),
    ("sstore.netMetering", Lean.Json.bool r.sstore.netMetering),
    ("sstore.stipendSentry", Lean.Json.bool r.sstore.stipendSentry),
    ("settle.refundQuotient", jNat r.settlement.refundQuotient),
    ("settle.selfdestructRefund", jNat r.settlement.selfdestructRefund),
    ("settle.selfdestructOnlyCreated",
      Lean.Json.bool r.settlement.selfdestructOnlyCreated),
    ("settle.touchedSweep", Lean.Json.bool r.settlement.touchedSweep),
    ("settle.eraseEmptyOnModify", Lean.Json.bool r.settlement.eraseEmptyOnModify),
    ("txr.maxType", jNat r.transactionRules.maxType),
    ("txr.dataNonZero", jNat r.transactionRules.dataNonZero),
    ("txr.calldataFloor", Lean.Json.bool r.transactionRules.calldataFloor),
    ("txr.warmCoinbase", Lean.Json.bool r.transactionRules.warmCoinbase),
    ("creation.initCodeLimit", Lean.Json.bool r.creation.initCodeLimit),
    ("creation.rejectEf", Lean.Json.bool r.creation.rejectReservedFirstByte),
    -- Proof of work under the same `present` + `null` convention: no numbers
    -- once the seal leaves the execution layer.
    ("pow.present", Lean.Json.bool r.proofOfWork.isSome),
    ("pow.blockReward", jOptNat (r.proofOfWork.map ProofOfWorkRules.blockReward)),
    ("pow.bombDelay", jOptNat (r.proofOfWork.map ProofOfWorkRules.bombDelay)),
    ("sys.beaconRoots", Lean.Json.bool r.systemCalls.beaconRoots),
    ("sys.historyStorage", Lean.Json.bool r.systemCalls.historyStorage),
    ("bn254.add", jNat r.altBn128.add),
    ("bn254.mul", jNat r.altBn128.mul),
    ("bn254.pairingBase", jNat r.altBn128.pairingBase),
    ("bn254.pairingPerPair", jNat r.altBn128.pairingPerPair),
    ("modexpComplexity",
      Lean.Json.str (match r.modexpComplexity with
        | .eip198 => "eip198" | .eip2565 => "eip2565")),
    ("requests",
      Lean.Json.arr ((r.requests.map (fun p =>
        Lean.Json.arr #[jNat p.fst.toNat,
          Lean.Json.str (Address.toGateHex p.snd)])).toArray))
  ]

/-- `jaune --rules <fork>`.

A fork whose rules this build does not implement is refused here exactly
as it is everywhere else: there is nothing to print, and printing another
fork's record would be the silent fallback the whole architecture exists to
prevent. No declared fork is in that state at this revision: all seventeen
resolve (`Fork.unimplemented = []`). The refusal path, `UnsupportedForkError`
through `Fork.rules`, stays because a fork identity declared ahead of its rules
must never fall back to another fork's record, and because
`scripts/check-fork-constants.sh` asserts its text.
The gate's fork list and `Fork.supported` are the same list by construction. -/
def runRulesPrinter (label : String) : IO Unit := do
  let some f := Fork.ofString? label
    | .throw
        s!"error : unknown --rules label {repr label}; declared labels are \
           {Fork.all.map Fork.toString}"
  let rules ← IO.ofExcept (f.rules.mapError SupportError.render)
  -- Named rather than dot-notated: this file `open`s `Jaune` but is not in it,
  -- so the definition above lands at the root while `ForkRules` is `Jaune`'s.
  .println (ForkRules.toGateJson rules).pretty

/-- `jaune --rules-literal <fork>`: the committed rule literal, even refused.

Evidence surface for `scripts/check-fork-constants.sh` (goal U10): it prints
`Fork.ruleSet` -- the total function every declared fork's literal lives
under -- through the same `toGateJson` as `--rules`, so the gate can compare
the twelve pre-Prague literals against the pinned `execution-specs` modules.
At this revision every declared fork also resolves through `--rules`, so the
two agree; the literal printer remains for a fork declared ahead of its rules.
Execution never reads this: every runner resolves through `Fork.rules?` /
`Fork.rules`, which refuse an unresolved fork with `UnsupportedForkError`. -/
def runRulesLiteralPrinter (label : String) : IO Unit := do
  let some f := Fork.ofString? label
    | .throw
        s!"error : unknown --rules-literal label {repr label}; declared labels \
           are {Fork.all.map Fork.toString}"
  .println (ForkRules.toGateJson f.ruleSet).pretty

/-- `jaune --mainnet-schedule`: `mainnetChainConfig`'s activation criterion for
every declared fork, as the constants gate compares it
against each EELS fork module's `FORK_CRITERIA` (`criterionGateJson`; `null`
for a fork the schedule does not activate). Read from the schedule itself, so
the printer reports what the build activates rather than a second copy. -/
def mainnetScheduleJson : Lean.Json :=
  Lean.Json.mkObj (Fork.all.map fun f =>
    (f.toString, criterionGateJson (mainnetCriterion? f)))

-- Goal B's `--rules-partial` printer and `ForkRules.toMeteringGateJson`, the
-- metering vehicle's partial view, are retired with the vehicle: every
-- declared fork is printed whole by `--rules`.

/-- `jaune --jumpdest-control <seed> <blobs> <size>`: the programme's D8
random-blob control for the jump-destination analysis (goal C, G4).

For each reproducible pseudo-random byte array, compare the pinned forward
walk with the interpreter's backward scan `jumpable` at EIP-7954's 64 KiB
code ceiling. The pinned walk is now the legacy walk by definition; their
identity is proved by `pinnedJumpDestsFrom_eq_legacy` and needs no sampled
comparison. This control covers only the remaining, unproved bridge to
`jumpable`, and records its scan time for programme R3. -/
def runJumpdestControl (seedStr blobsStr sizeStr : String) : IO Bool := do
  let some seed := seedStr.toNat?
    | .throw s!"error : --jumpdest-control seed is not a number: {repr seedStr}"
  let some blobs := blobsStr.toNat?
    | .throw s!"error : --jumpdest-control blob count is not a number: {repr blobsStr}"
  let some size := sizeStr.toNat?
    | .throw s!"error : --jumpdest-control size is not a number: {repr sizeStr}"
  if blobs = 0 ∨ size = 0 then
    IO.println
      s!"RED — jumpdest-control: 0 blobs or 0 bytes compares nothing; an empty \
         control is never a vacuous pass"
    return false
  let mut ok := true
  let mut slowestMs : Nat := 0
  let mut slowestBlob : Nat := 0
  let mut slowestWalkMs : Nat := 0
  let mut destinations : Nat := 0
  let mut stackAccessBytes : Nat := 0
  for i in List.range blobs do
    let tGen ← IO.monoMsNow
    -- Knuth's MMIX LCG on `UInt64`; the top byte of each state is the next
    -- code byte, so every opcode value is equally likely and the three
    -- EIP-8024 bytes appear about `3 * size / 256` times per blob.
    let mut x : UInt64 := (seed + i).toUInt64 * 6364136223846793005 + 1442695040888963407
    let mut arr : Array UInt8 := Array.mkEmpty size
    for _ in List.range size do
      x := x * 6364136223846793005 + 1442695040888963407
      arr := arr.push (x >>> 56).toUInt8
    let cd : ByteArray := ⟨arr⟩
    stackAccessBytes := stackAccessBytes +
      (arr.toList.filter (fun b => b = 0xE6 ∨ b = 0xE7 ∨ b = 0xE8)).length
    -- Each phase's result is printed before the next timestamp is taken, so
    -- the compiler cannot float the pure computation past the clock read.
    IO.println s!"blob {i}: {cd.size} bytes generated, {stackAccessBytes} stack-access byte(s) so far"
    (← IO.getStdout).flush
    let tWalk ← IO.monoMsNow
    let pinned := pinnedJumpDestinationsFrom cd 0
    IO.println s!"blob {i}: pinned walk: {pinned.length} destination(s)"
    (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let scanned := (List.range size).filter (jumpable cd)
    IO.println s!"blob {i}: jumpable scan: {scanned.length} destination(s)"
    (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    IO.println
      s!"blob {i}: generate {tWalk - tGen} ms, pinned walk {t0 - tWalk} ms, \
         jumpable scan {t1 - t0} ms"
    if t0 - tWalk > slowestWalkMs then
      slowestWalkMs := t0 - tWalk
    if t1 - t0 > slowestMs then
      slowestMs := t1 - t0
      slowestBlob := i
    destinations := destinations + pinned.length
    if pinned ≠ scanned then
      IO.println s!"RED — jumpdest-control: blob {i}: pinned walk ≠ jumpable scan"
      ok := false
  if ok then
    IO.println
      s!"OK — jumpdest-control: {blobs} blob(s) × {size} bytes (seed {seed}): \
         pinned walk = jumpable on every blob; {destinations} \
         destination(s), {stackAccessBytes} DUPN/SWAPN/EXCHANGE byte(s); slowest \
         jumpable scan {slowestMs} ms (blob {slowestBlob}); slowest forward walk \
         {slowestWalkMs} ms"
  else
    IO.println
      s!"RED — jumpdest-control: {blobs} blob(s) × {size} bytes (seed {seed}): \
         a walk disagreed; see the lines above"
  return ok

inductive FixturePostSource where
  | postState | postStateHash

/-- Return the source actually selected by the existing post-state reader.
A successfully converted postState wins; any conversion failure falls back. -/
def getPostStateRootWithSource (json : Lean.Json) : IO (U256 × FixturePostSource) :=
  ( do let stateJson ← json.find "postState"
       let state ← stateJson.toWorld
       .ok (state.root, .postState) ) <|>
  (do let root ← json.find "postStateHash" >>= Lean.Json.toIOU256
      pure (root, .postStateHash))

def getPostStateRoot (json : Lean.Json) : IO U256 :=
  Prod.fst <$> getPostStateRootWithSource json

def Except.toIO {ξ : Type} : Except String ξ → IO ξ
  | .ok x => .ok x
  | .error err => .throw err


/-- Golden-message capture for the integrity plan's P0.7.

When `JAUNE_MSG_LOG` names a file, every fixture-observed rendered rejection
message — the raw diagnostic text an expected-invalid block actually failed
with — is appended to it, one message per line. The typed-error migration
(Steps 9–10) uses two full-tier captures, one before and one after each
producer change, to prove the observed rendered diagnostics are byte-identical.
Off (the ordinary case), this is a single environment probe per rejection. -/
def logObservedMessage (err : String) : IO Unit := do
  match (← IO.getEnv "JAUNE_MSG_LOG") with
  | none => pure ()
  | some path =>
    IO.FS.withFile path .append fun h =>
      h.putStr ((err.replace "\n" "\\n") ++ "\n")

/-- The rules this fixture's `network` label applies to a candidate.

A static label names its fork outright. A transition label is a *schedule*, so
each block's own timestamp decides which rules it runs under -- which is the
whole content of a transition fixture -- and the schedule's usability and
chain identity are checked first, in the order `addBlockToChainUsing` checks
them. -/
def fixtureImportFork (spec : NetworkSpec) (chainId : UInt64)
    (parent : CheckedBlockChain) (header : Header) : Except ImportFailure Fork := do
  match spec with
  | .static f => .ok f
  | .transition t =>
    -- Exactly what `addBlockToChainUsingE` checks, in its order: the schedule
    -- is usable, it names this chain, and only then does the candidate's own
    -- timestamp select the fork.
    let cfg := t.chainConfig chainId
    Except.mapError ImportFailure.context cfg.validate
    Except.mapError ImportFailure.context (cfg.checkChainId parent.val)
    Except.mapError ImportFailure.ofLookup (cfg.forkAt header.number header.timestamp)

/-- Strictly decode a fixture block's body under the fork that runs it.

The wire shape is fork-relative (three elements before Shanghai carry no
withdrawals list), so the header -- whose own encoding is fork-independent
-- is read first to select the block's fork: a static label names it, a
transition label resolves it from the header's number and timestamp through
its chain configuration, the same resolution `fixtureImportFork` applies once
the parent is known. A body that does not decode under its fork's rules is
the scored `decode` verdict, exactly as the single-shape decoder's failures
were; only the rule lookup itself is an import failure. -/
def decodeFixtureBlockBody (spec : NetworkSpec) (chainId : UInt64)
    (blockRlp : Bytes) : Except ImportFailure (Except DecodeError Block) :=
  match (Bytes.toRlpItem? blockRlp).toExcept
      (DecodeError.structure "block RLP" "cannot decode the outer RLP item") with
  | .error e => .ok (.error e)
  | .ok blt =>
    match blt with
    | .list (headerBlt :: _) =>
      match headerBlt.toExceptHeader with
      | .error e => .ok (.error e)
      | .ok header =>
        match spec with
        | .static f =>
          match f.rules with
          | .error err => .error (.support err)
          | .ok rules => .ok ((rlpToBlockTypedAt rules blockRlp).map (·.1))
        | .transition t =>
          match (t.chainConfig chainId).forkAt header.number header.timestamp with
          | .error err => .error (ImportFailure.ofLookup err)
          | .ok f =>
            match f.rules with
            | .error err => .error (.support err)
            | .ok rules => .ok ((rlpToBlockTypedAt rules blockRlp).map (·.1))
    | _ => .ok (.error (DecodeError.structure "block"
      "expected [header, transactions, ommers, withdrawals] lists"))

/-- Strictly decode a fixture block once, select its parent snapshot by the
decoded `parentHash`, and import it into that snapshot through the checked
core. The result is the canonical two-level shape: an operational
`ImportFailure` on the outer channel -- which the runner can only ever report
as a harness fault, never score -- and a typed candidate verdict on the inner
one. Nothing is rendered here; text appears only at the logging and reporting
boundary.

The block is decoded in its fork's wire shape (see `decodeFixtureBlockBody`)
and normalised to the canonical four-element form before the envelope is
built. The parent is a `CheckedBlockChain`, so its integrity is evidence
rather than a recomputation, and the child snapshot this returns carries the
same evidence -- built from the checks the import already performed. -/
def evaluateFixtureBlockObserved (spec : NetworkSpec) (chainId : UInt64)
    (store : ChainStore) (blockRlp : Bytes) : FixtureObserved CheckedBlockChain :=
  match decodeFixtureBlockBody spec chainId blockRlp with
  | .error failure => ⟨none, none, .error failure⟩
  | .ok (.error reason) => ⟨none, none, .ok (.inr (.decode reason))⟩
  | .ok (.ok block) =>
    match hnorm : rlpToBlock (block.toRlpItem.toBytes) with
    | .error _ => ⟨none, none, .error (.internal (.assertion (.text
        "normalised fixture block does not strictly re-decode")))⟩
    | .ok ⟨canon, _⟩ =>
      match store.findParent canon.header.parentHash with
      | .error reason => ⟨some canon.header.parentHash, none, .ok (.inr (.block reason))⟩
      | .ok parent =>
        let outcome :=
          match fixtureImportFork spec chainId parent canon.header with
          | .error failure => .error failure
          | .ok f =>
            match spec with
            | .static _ =>
              match him : addBlockToChainChecked f parent
                  (CanonicalBlock.ofDecode hnorm) with
              | .error failure => .error failure
              | .ok (.inr rejection) => .ok (.inr rejection)
              | .ok (.inl _) => .ok (.inl (CheckedBlockChain.ofImport him))
            | .transition t =>
              match him : addBlockToChainScheduledChecked (t.chainConfig chainId) f parent
                  (CanonicalBlock.ofDecode hnorm) with
              | .error failure => .error failure
              | .ok (.inr rejection) => .ok (.inr rejection)
              | .ok (.inl _) => .ok (.inl (CheckedBlockChain.ofScheduledImport him))
        ⟨some canon.header.parentHash, some parent, outcome⟩

/-- Strict and diagnostic policies project the same single checked evaluator. -/
def evaluateFixtureBlock (spec : NetworkSpec) (chainId : UInt64) (store : ChainStore)
    (blockRlp : Bytes) : Except ImportFailure (ImportOutcome CheckedBlockChain) :=
  (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome

/-- Exact erasure to the previous typed evaluator, including scheduled London
import dispatch. The old expression exists only in this proposition. -/
theorem evaluateFixtureBlockObserved_erases (spec : NetworkSpec) (chainId : UInt64)
    (store : ChainStore) (blockRlp : Bytes) :
    (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome =
    match decodeFixtureBlockBody spec chainId blockRlp with
    | .error failure => .error failure
    | .ok (.error reason) => .ok (.inr (.decode reason))
    | .ok (.ok block) =>
      -- The checked import core reasons about the canonical four-element form
      -- under every fork, so the fork-relative body is normalised through its
      -- own re-encoding before the envelope is built. Every part was strictly
      -- decoded, so the normalised bytes strictly re-decode by construction; a
      -- failure here is a stated invariant not holding, never a verdict. The
      -- parent is already a checked snapshot, so no state root is recomputed
      -- for it.
      match hnorm : rlpToBlock (block.toRlpItem.toBytes) with
      | .error _ =>
        .error (.internal (.assertion (.text
          "normalised fixture block does not strictly re-decode")))
      | .ok ⟨canon, _⟩ =>
        match store.findParent canon.header.parentHash with
        | .error reason => .ok (.inr (.block reason))
        | .ok parent =>
          match fixtureImportFork spec chainId parent canon.header with
          | .error failure => .error failure
          | .ok f =>
            match spec with
            | .static _ =>
              match him : addBlockToChainChecked f parent
                  (CanonicalBlock.ofDecode hnorm) with
              | .error failure => .error failure
              | .ok (.inr rejection) => .ok (.inr rejection)
              | .ok (.inl _) => .ok (.inl (CheckedBlockChain.ofImport him))
            | .transition t =>
              match him : addBlockToChainScheduledChecked (t.chainConfig chainId) f parent
                  (CanonicalBlock.ofDecode hnorm) with
              | .error failure => .error failure
              | .ok (.inr rejection) => .ok (.inr rejection)
              | .ok (.inl _) => .ok (.inl (CheckedBlockChain.ofScheduledImport him)) := by
  unfold evaluateFixtureBlockObserved
  split
  · rfl
  · rfl
  · split
    · rfl
    · split <;> rfl

/-! ### The evaluator runs `BlockChain.runBlock`

Goal `jaune-adequacy-and-names-v1`, A2: on a decoded block whose parent the store holds,
`evaluateFixtureBlockObserved` accepts exactly when the block-size check of EIP-7934 passes and
`BlockChain.runBlock` succeeds, under the configuration the fixture's label names
(`fixtureChainConfig`), with the same post-chain. Both scheduled lanes are covered: a static
label through `ChainConfig.single`, a transition label through its schedule. The chain-identity
premise is the store's invariant (`ChainStore.OnChain`): genesis carries the fixture's chain
identity and every accepted child keeps its parent's. Proof-only: nothing below runs. -/

/-- The chain configuration a fixture's network label runs its blocks under: the label's one
fork from genesis, or its transition schedule, with the fixture's chain identity. -/
def fixtureChainConfig (spec : NetworkSpec) (chainId : UInt64) : ChainConfig :=
  match spec with
  | .static f => ChainConfig.single chainId f
  | .transition t => t.chainConfig chainId

/-- Every snapshot in the store carries the chain identity `chainId`. -/
def Jaune.ChainStore.OnChain (store : ChainStore) (chainId : UInt64) : Prop :=
  ∀ hash chain, store.find? hash = some chain → chain.val.chainId = chainId

theorem Jaune.ChainStore.OnChain.insert {store : ChainStore} {chainId : UInt64}
    {chain : CheckedBlockChain} (hstore : store.OnChain chainId)
    (hchain : chain.val.chainId = chainId) : (store.insert chain).OnChain chainId := by
  intro hash found hfound
  unfold ChainStore.insert ChainStore.find? at hfound
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hfound
  split at hfound
  · cases hfound
    exact hchain
  · exact hstore hash found hfound

theorem Jaune.ChainStore.onChain_init {genesis : CheckedBlockChain} {chainId : UInt64}
    (hgenesis : genesis.val.chainId = chainId) : (ChainStore.init genesis).OnChain chainId := by
  have hempty : (⟨Std.TreeMap.empty⟩ : ChainStore).OnChain chainId := by
    intro hash found hfound
    simp [ChainStore.find?] at hfound
  exact hempty.insert hgenesis

/-- The runner's genesis snapshot carries the fixture's chain identity. -/
theorem Jaune.ChainStore.onChain_init_ofGenesis {cb : CanonicalBlock} {state : State}
    {chainId : UInt64} {hnum hcanon hroot} :
    (ChainStore.init (CheckedBlockChain.ofGenesis cb state chainId hnum hcanon hroot)).OnChain
      chainId :=
  ChainStore.onChain_init rfl

theorem Jaune.ChainStore.OnChain.findParent {store : ChainStore} {chainId : UInt64}
    {hash : Hash32} {parent : CheckedBlockChain} (hstore : store.OnChain chainId)
    (h : store.findParent hash = .ok parent) : parent.val.chainId = chainId := by
  unfold ChainStore.findParent at h
  split at h
  · rename_i found hfound
    cases h
    exact hstore hash _ hfound
  · split at h <;> cases h

private theorem forkAt_validate {cfg : ChainConfig} {number timestamp : Nat} {f : Fork}
    (h : cfg.forkAt number timestamp = .ok f) : cfg.validate = .ok () := by
  unfold ChainConfig.forkAt at h
  cases hv : cfg.validate with
  | error e => simp [hv, Except.mapError, bind, Except.bind] at h
  | ok u => rfl

/-- On a transition label, with the parent on the fixture's chain, the evaluator's fork is
the schedule's fork for the header. -/
theorem fixtureImportFork_transition_eq_ok_iff {t : ForkTransition} {chainId : UInt64}
    {parent : CheckedBlockChain} {header : Header} {f : Fork}
    (hchain : parent.val.chainId = chainId) :
    fixtureImportFork (.transition t) chainId parent header = .ok f ↔
      (t.chainConfig chainId).forkAt header.number header.timestamp = .ok f := by
  have hid : (t.chainConfig chainId).checkChainId parent.val = .ok () := by
    simp [ChainConfig.checkChainId, ForkTransition.chainConfig, hchain]
  unfold fixtureImportFork
  constructor
  · intro h
    cases hv : (t.chainConfig chainId).validate with
    | error e => simp [hv, Except.mapError, bind, Except.bind] at h
    | ok u =>
      cases hf : (t.chainConfig chainId).forkAt header.number header.timestamp with
      | error e => simp [hv, hid, hf, Except.mapError, bind, Except.bind] at h
      | ok g => simpa [hv, hid, hf, Except.mapError, bind, Except.bind] using h
  · intro hf
    simp [forkAt_validate hf, hid, hf, Except.mapError, bind, Except.bind]

/-- A2: on a decoded block whose parent the store holds, on the fixture's chain, the
evaluator accepts with post-chain `post` exactly when the block-size check passes under the
block's fork and `BlockChain.runBlock` succeeds with `post`. -/
theorem evaluateFixtureBlockObserved_accepts_iff {spec : NetworkSpec} {chainId : UInt64}
    {store : ChainStore} {blockRlp : Bytes} {block canon : Block} {hash : U256}
    {parent : CheckedBlockChain} {post : BlockChain}
    (hdecode : decodeFixtureBlockBody spec chainId blockRlp = .ok (.ok block))
    (hnorm : rlpToBlock block.toRlpItem.toBytes = .ok ⟨canon, hash⟩)
    (hparent : store.findParent canon.header.parentHash = .ok parent)
    (hchain : parent.val.chainId = chainId) :
    (∃ child, (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome = .ok (.inl child) ∧
        child.val = post) ↔
      ∃ f, (fixtureChainConfig spec chainId).forkAt canon.header.number canon.header.timestamp =
          .ok f ∧
        checkBlockRlpSize f.ruleSet.block block.toRlpItem.toBytes.length = .ok () ∧
        BlockChain.runBlock (fixtureChainConfig spec chainId) parent.val canon = .ok post := by
  unfold evaluateFixtureBlockObserved
  simp only [hdecode]
  split
  · rename_i herr
    rw [hnorm] at herr
    cases herr
  · rename_i canon' hash' hnorm'
    rw [hnorm] at hnorm'
    cases hnorm'
    simp only [hparent]
    cases spec with
    | static f =>
      have hlib := addBlockToChainChecked_accepts_iff (fork := f) (post := post)
        (cb := CanonicalBlock.ofDecode hnorm) hchain
      rw [show (CanonicalBlock.ofDecode hnorm).rawSize = block.toRlpItem.toBytes.length from rfl,
        show (CanonicalBlock.ofDecode hnorm).block = canon from rfl] at hlib
      simp only [fixtureImportFork, fixtureChainConfig, ChainConfig.single_forkAt,
        Except.ok.injEq, exists_eq_left']
      split
      · rename_i failure him
        rw [him] at hlib
        simp only [reduceCtorEq, false_iff] at hlib
        simpa using hlib
      · rename_i rejection him
        rw [him] at hlib
        simp only [Except.ok.injEq, reduceCtorEq, false_iff] at hlib
        simpa using hlib
      · rename_i post' him
        rw [him] at hlib
        simp only [Except.ok.injEq, Sum.inl.injEq] at hlib
        rw [← hlib]
        constructor
        · rintro ⟨c, hc, hv⟩
          cases hc
          exact hv
        · rintro rfl
          exact ⟨_, rfl, rfl⟩
    | transition t =>
      simp only [fixtureChainConfig]
      cases hfi : fixtureImportFork (.transition t) chainId parent canon.header with
      | error failure =>
        simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists, not_and]
        intro f hf
        rw [← fixtureImportFork_transition_eq_ok_iff hchain, hfi] at hf
        cases hf
      | ok f =>
        have hf := (fixtureImportFork_transition_eq_ok_iff hchain).mp hfi
        have hid : (t.chainConfig chainId).checkChainId parent.val = .ok () := by
          simp [ChainConfig.checkChainId, ForkTransition.chainConfig, hchain]
        have hlib := addBlockToChainScheduledChecked_accepts_iff (post := post)
          (cb := CanonicalBlock.ofDecode hnorm) hid hf
        rw [show (CanonicalBlock.ofDecode hnorm).rawSize = block.toRlpItem.toBytes.length from rfl,
          show (CanonicalBlock.ofDecode hnorm).block = canon from rfl] at hlib
        have hrhs : (∃ g, (t.chainConfig chainId).forkAt canon.header.number
              canon.header.timestamp = .ok g ∧
            checkBlockRlpSize g.ruleSet.block block.toRlpItem.toBytes.length = .ok () ∧
            BlockChain.runBlock (t.chainConfig chainId) parent.val canon = .ok post) ↔
            checkBlockRlpSize f.ruleSet.block block.toRlpItem.toBytes.length = .ok () ∧
              BlockChain.runBlock (t.chainConfig chainId) parent.val canon = .ok post := by
          constructor
          · rintro ⟨g, hg, hs, hr⟩
            rw [hf] at hg
            cases hg
            exact ⟨hs, hr⟩
          · rintro ⟨hs, hr⟩
            exact ⟨f, hf, hs, hr⟩
        rw [hrhs]
        dsimp only
        split
        · rename_i failure him
          rw [him] at hlib
          simp only [reduceCtorEq, false_iff] at hlib
          simpa using hlib
        · rename_i rejection him
          rw [him] at hlib
          simp only [Except.ok.injEq, reduceCtorEq, false_iff] at hlib
          simpa using hlib
        · rename_i post' him
          rw [him] at hlib
          simp only [Except.ok.injEq, Sum.inl.injEq] at hlib
          rw [← hlib]
          constructor
          · rintro ⟨c, hc, hv⟩
            cases hc
            exact hv
          · rintro rfl
            exact ⟨_, rfl, rfl⟩

/-- An accepted block was decoded, normalised and given a stored parent. -/
theorem evaluateFixtureBlockObserved_accepted {spec : NetworkSpec} {chainId : UInt64}
    {store : ChainStore} {blockRlp : Bytes} {child : CheckedBlockChain}
    (h : (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome = .ok (.inl child)) :
    ∃ (block canon : Block) (hash : U256) (parent : CheckedBlockChain),
      decodeFixtureBlockBody spec chainId blockRlp = .ok (.ok block) ∧
      rlpToBlock block.toRlpItem.toBytes = .ok ⟨canon, hash⟩ ∧
      store.findParent canon.header.parentHash = .ok parent := by
  unfold evaluateFixtureBlockObserved at h
  split at h
  · cases h
  · cases h
  · rename_i block hdecode
    split at h
    · cases h
    · rename_i canon hash hnorm
      split at h
      · cases h
      · rename_i parent hparent
        exact ⟨block, canon, hash, parent, hdecode, hnorm, hparent⟩

/-- The store invariant: an accepted child of a store on the fixture's chain is on that chain,
so the store the runner folds stays on it, and every parent the evaluator selects carries the
fixture's chain identity. -/
theorem Jaune.ChainStore.OnChain.evaluate {spec : NetworkSpec} {chainId : UInt64}
    {store : ChainStore} {blockRlp : Bytes} {child : CheckedBlockChain}
    (hstore : store.OnChain chainId)
    (h : (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome = .ok (.inl child)) :
    child.val.chainId = chainId ∧ (store.addResult (.inl child)).OnChain chainId := by
  obtain ⟨block, canon, hash, parent, hdecode, hnorm, hparent⟩ :=
    evaluateFixtureBlockObserved_accepted h
  have hchain := hstore.findParent hparent
  obtain ⟨f, _, _, hrun⟩ := (evaluateFixtureBlockObserved_accepts_iff (post := child.val)
    hdecode hnorm hparent hchain).mp ⟨child, h, rfl⟩
  obtain ⟨_, _, _, _, _, hid⟩ := BlockChain.runBlock_eq_ok hrun
  have hc : child.val.chainId = chainId := hid.trans hchain
  exact ⟨hc, hstore.insert hc⟩

/-- A2 on the runner's store: with the store on the fixture's chain (which `ChainStore.init`
of the runner's genesis is, and every accepted block keeps), the evaluator accepts a decoded
block with a stored parent exactly when the block-size check passes and `runBlock` succeeds. -/
theorem evaluateFixtureBlockObserved_accepts_iff_of_onChain {spec : NetworkSpec}
    {chainId : UInt64} {store : ChainStore} {blockRlp : Bytes} {block canon : Block}
    {hash : U256} {parent : CheckedBlockChain} {post : BlockChain}
    (hstore : store.OnChain chainId)
    (hdecode : decodeFixtureBlockBody spec chainId blockRlp = .ok (.ok block))
    (hnorm : rlpToBlock block.toRlpItem.toBytes = .ok ⟨canon, hash⟩)
    (hparent : store.findParent canon.header.parentHash = .ok parent) :
    (∃ child, (evaluateFixtureBlockObserved spec chainId store blockRlp).outcome = .ok (.inl child) ∧
        child.val = post) ↔
      ∃ f, (fixtureChainConfig spec chainId).forkAt canon.header.number canon.header.timestamp =
          .ok f ∧
        checkBlockRlpSize f.ruleSet.block block.toRlpItem.toBytes.length = .ok () ∧
        BlockChain.runBlock (fixtureChainConfig spec chainId) parent.val canon = .ok post :=
  evaluateFixtureBlockObserved_accepts_iff hdecode hnorm hparent (hstore.findParent hparent)

/-- The exact-TTD lane runs `BlockChain.runBlock` too, one direction: every accepted block of
a valid ledger passed the block-size check and was run by `runBlock` from its stored parent,
under the single-fork configuration of the fork the ledger's phase selected, with the
genesis chain identity. The fork is chosen by total difficulty, which no `ChainConfig`
schedule expresses, so this lane has no schedule-level `iff`. -/
theorem Jaune.FixtureTerminalTotalDifficulty.accepted_runBlock
    {genesis : CheckedBlockChain} {store : FixtureTerminalTotalDifficulty.Store} {raw : Bytes}
    (hvalid : FixtureTerminalTotalDifficulty.Valid genesis store)
    (result : FixtureTerminalTotalDifficulty.Accepted store raw) :
    ∃ (parent : FixtureTerminalTotalDifficulty.Entry) (f : Fork) (cb : CanonicalBlock),
      store.find? result.child.tip.header.parentHash = some parent ∧
      cb.block = result.child.tip ∧
      checkBlockRlpSize f.ruleSet.block cb.rawSize = .ok () ∧
      BlockChain.runBlock (ChainConfig.single genesis.val.chainId f) parent.chain.val cb.block =
        .ok result.child.val := by
  obtain ⟨header, parent, _, _, canon, _, _, _, normalized, accepted, _, found, _, _, _,
    hheader, hchild, htip⟩ := FixtureTerminalTotalDifficulty.accepted_selected_decode_import result
  have hid := FixtureTerminalTotalDifficulty.origin_chainId (hvalid.2 _ _ found).2
  obtain ⟨hs, hr⟩ := (addBlockToChainChecked_accepts_iff hid).mp accepted
  refine ⟨parent, _, CanonicalBlock.ofDecode normalized, ?_, htip.symm, hs, ?_⟩
  · rw [htip, hheader]
    exact found
  · rw [hchild]
    exact hr

/-- Score one failed block evaluation against the fixture's expected set.

`err` is the rendered diagnostic (logged for the golden corpus and echoed in
reports); `actual?` is the constructor classification -- `none` for an
operational `ImportFailure`, which has no classification by type, and for the
knowingly unmapped rejection reasons. Classification never reads `err`. -/
def requireExpectedFailure (idx : Nat) (chainname : String)
    (expected : List FixtureException) (err : String)
    (actual? : Option FixtureException) : IO Unit := do
  logObservedMessage err
  match actual? with
  | none =>
    .throw s!"BLOCK #{idx} ({chainname}) failed with an unknown actual error\n\
      raw actual: {repr err}\ncanonical actual: <unknown>\n\
      expected: {expected.map FixtureException.toString}"
  | some actual =>
    if expected.contains actual then
      .println s!"EXPECTED INVALID BLOCK #{idx} ({chainname}) : {actual.toString}"
    else
      .throw s!"BLOCK #{idx} ({chainname}) exception mismatch\n\
        raw actual: {repr err}\ncanonical actual: {actual.toString}\n\
        expected: {expected.map FixtureException.toString}"

/-- Process every fixture block in list order while deriving ancestry only
from each decoded header's `parentHash`. Expected-invalid blocks are checked
exactly, leave the snapshot store unchanged, and never stop later blocks. -/
private def processBlockJsonsWith {σ : Type}
    (caseNetwork : String)
    (evaluate : σ → Bytes → Except ImportFailure
      (ImportOutcome (CheckedBlockChain × σ))) (store : σ) :
    List (Nat × Lean.Json) → IO σ
  | ⟨idx, blockJson⟩ :: rest => do
    -- Hand-authored blockchain fixtures carry `chainname`; blockchain tests
    -- generated from GeneralStateTests do not.  The label is diagnostic only:
    -- ancestry is always selected from the decoded parent hash.
    let chainname :=
      (blockJson.find? "chainname" >>= Lean.Json.toString?).getD "default"
    .println s!"BLOCK INDEX : {idx}"
    .println s!"CHAIN NAME : {chainname}"
    let ⟨selected, blockRlp⟩ ← readFixtureBlock caseNetwork blockJson
    let rawExpected? := selected.selected.map Prod.snd >>= Lean.Json.toString?
    let expected? ←
      match rawExpected? with
      | none => pure none
      | some raw =>
        match FixtureException.parseExpectation raw with
        | .ok expected => pure (some expected)
        | .error err =>
          .throw s!"BLOCK #{idx} ({chainname}) has invalid expectException: {err}"
    match evaluate store blockRlp with
    | .error failure =>
      -- An operational failure: the question was not answered, so this can
      -- never satisfy an expected exception -- with or without an
      -- expectation, the fixture fails.
      match expected? with
      | none =>
        .throw s!"BLOCK #{idx} ({chainname}) was expected valid but failed\n\
          raw actual: {repr failure.render}\ncanonical actual: <unknown canonical identity>"
      | some expected =>
        requireExpectedFailure idx chainname expected failure.render none
        processBlockJsonsWith caseNetwork evaluate store rest
    | .ok (.inr consensusRejection) =>
      -- An Amsterdam access-list hash rejection is refined with the fixture's
      -- published list before scoring; every other rejection passes through.
      let rejection ← refineBlockAccessListRejection blockJson blockRlp consensusRejection
      match expected? with
      | none =>
        .throw s!"BLOCK #{idx} ({chainname}) was expected valid but failed\n\
          raw actual: {repr rejection.render}\ncanonical actual: \
          {((FixtureException.ofBlockRejection rejection).map
             FixtureException.toString).getD "<unknown canonical identity>"}"
      | some expected =>
        requireExpectedFailure idx chainname expected rejection.render
          (FixtureException.ofBlockRejection rejection)
        processBlockJsonsWith caseNetwork evaluate store rest
    | .ok (.inl (child, next)) =>
      match expected? with
      | some expected =>
        .throw s!"BLOCK #{idx} ({chainname}) was expected invalid but imported\n\
          expected: {expected.map FixtureException.toString}\n\
          computed tip: {child.tipHash}"
      | none =>
        processBlockJsonsWith caseNetwork evaluate next rest
  | [] => .ok store

/-- The sole scheduled store update pairs the checked child with its next store. -/
private def evaluateScheduledStore (spec : NetworkSpec) (chainId : UInt64)
    (store : ChainStore) (raw : Bytes) : FixtureObserved (CheckedBlockChain × ChainStore) :=
  (evaluateFixtureBlockObserved spec chainId store raw).map
    (fun child => (child, store.addResult (.inl child)))

/-- The TTD observer retains its proof-produced atomic next ledger. -/
private def evaluateTTDStore (store : FixtureTerminalTotalDifficulty.Store) (raw : Bytes) :
    FixtureObserved (CheckedBlockChain × FixtureTerminalTotalDifficulty.Store) :=
  (FixtureTerminalTotalDifficulty.evaluateObserved store raw).map (fun result => (result.child, result.next))

/-- Scheduled imports retain their existing decoder and London dispatch. -/
def processBlockJsons (caseNetwork : String) (spec : NetworkSpec) (chainId : UInt64) (store : ChainStore)
    (blocks : List (Nat × Lean.Json)) : IO ChainStore :=
  processBlockJsonsWith caseNetwork (fun store raw =>
    (evaluateScheduledStore spec chainId store raw).outcome) store blocks

/-- TTD acceptance already carries its indivisible branch-ledger update. -/
private def processTTDBlockJsons (caseNetwork : String) (store : FixtureTerminalTotalDifficulty.Store)
    (blocks : List (Nat × Lean.Json)) : IO FixtureTerminalTotalDifficulty.Store :=
  processBlockJsonsWith caseNetwork (fun store raw => (evaluateTTDStore store raw).outcome) store blocks

/-- Check a fixture's own declared blob schedule against the rules this run
will apply.

Current-mainnet fixtures state the target, ceiling, and base-fee update
fraction of every fork they use, as blob counts. Reading them here turns each
such fixture into an oracle for this build's `BlobSchedule` data -- which is
all a BPO fork consists of -- instead of trusting that both were transcribed
from the specification the same way. Older fixture families carry no `config`
section; where the declaration exists it is checked exactly, and requiring it
to exist on the current lane is the manifest generator's job. -/
def checkFixtureBlobSchedule (spec : FixtureNetwork) (json : Lean.Json) : IO Unit := do
  let some config := json.find? "config" | pure ()
  let some schedule := config.find? "blobSchedule" | pure ()
  for f in spec.forks do
    let rules ← IO.ofExcept (f.rules.mapError SupportError.render)
    -- A fork before Cancun has no blob schedule, and a transition fixture
    -- from one (`ShanghaiToCancunAtTime15k`) declares an entry for its blob
    -- fork only. Such a fork must have no entry; every fork with blob rules
    -- must have one, checked exactly as before.
    if !rules.header.blobGas then
      .guard (schedule.find? f.toString).isNone
        s!"error : fixture declares a blob schedule entry for {f}, which has none"
      continue
    let declared ← (schedule.find? f.toString).toIO
      s!"error : fixture declares a blob schedule but no entry for {f}"
    let target ← declared.find "target" >>= Lean.Json.toIOHexNat
    let ceiling ← declared.find "max" >>= Lean.Json.toIOHexNat
    let fraction ← declared.find "baseFeeUpdateFraction" >>= Lean.Json.toIOHexNat
    .guard (rules.blob.target = target * Gas.perBlob)
      s!"error : {f} blob target = {rules.blob.target}, fixture declares \
         {target} blobs = {target * Gas.perBlob}"
    .guard (rules.blob.max = ceiling * Gas.perBlob)
      s!"error : {f} blob maximum = {rules.blob.max}, fixture declares \
         {ceiling} blobs = {ceiling * Gas.perBlob}"
    .guard (rules.blob.baseFeeUpdateFraction = fraction)
      s!"error : {f} blob base-fee update fraction = \
         {rules.blob.baseFeeUpdateFraction}, fixture declares {fraction}"

/-- Shared original checked-genesis ingress. Strict and diagnostic modes
run these validations once through the identical implementation and ordering. -/
private def prepareFixtureCase (spec : FixtureNetwork) (json : Lean.Json) :
    IO (CheckedBlockChain × UInt64 × List Lean.Json) := do
  -- Every fork this case's network label can select must be one this build
  -- runs, and that is settled here -- before a header, a prestate, or a
  -- block is read. A declared fork whose rules a build did not implement
  -- would be outside its domain, not evidence about the candidate (no
  -- declared fork is in that state at this revision, but the check stays
  -- for any fork declared ahead of its rules): routed through
  -- the import path it would surface as `BLOCK #0 was expected valid but
  -- failed`, which reads as a verdict on a block this build never examined.
  -- A transition label is checked at both endpoints for the same reason,
  -- since its pre-fork blocks would otherwise run and only the post-fork
  -- ones refuse, halfway through a case.
  let _ ← IO.ofExcept
    ((spec.forks.mapM Fork.rules).mapError SupportError.render)
  checkFixtureBlobSchedule spec json

  let gbh_json ← json.find "genesisBlockHeader"
  let gbh ← gbh_json.toHeader
  let gb : Block := {header := gbh, transactions := [], ommers := [], withdrawals := []}
  let gbh_hash ← gbh_json.find "hash" >>= Lean.Json.toIOU256
  let gbh_hash' := (Rlp.Item.toBytes (Header.toRlpItem gbh)).keccak

  .guard
    (gbh_hash = gbh_hash')
    s!"error : genesis block header hash, expected = {gbh_hash}, computed = {gbh_hash'}"

  let genesisRLP ← json.find "genesisRLP" >>= Lean.Json.toIOBytes
  -- The genesis block's wire shape follows the fork active where it sits:
  -- withdrawals ride along from Shanghai, so a pre-Shanghai genesis block
  -- encodes three elements, not four. `Block.toBLT` always writes the
  -- withdrawals element (it is the canonical block encoding the proven
  -- paths hash and compare through); the fixture's `genesisRLP` is the
  -- fork's own encoding, so the comparison drops the element exactly when
  -- the genesis fork's rules do not carry withdrawals. A transition's
  -- genesis sits in its before era. Prague and later keep the four-element
  -- form, textually unchanged.
  let genesisFork ← IO.ofExcept (spec.genesisFork.rules.mapError SupportError.render)
  let genesisRLP' :=
    if genesisFork.header.withdrawalsRoot then gb.toRlpItem.toBytes
    else (Rlp.Item.list [Header.toRlpItem gb.header,
      .list (gb.transactions.map BytesOrTransactionToRlpItem),
      .list (gb.ommers.map Header.toRlpItem)]).toBytes
  .guard (genesisRLP = genesisRLP') "error : unexpected genesis block RLP."
  let (chainId : Nat) ←
    match gbh_json.find? "chainId" with
    | .none => .ok 1
    | .some chainIdJson => chainIdJson.toIOUInt64 <&> UInt64.toNat

  let preState ← json.find "pre" >>= Lean.Json.toWorldAt genesisFork

  -- P0.2 item 6. The genesis block enters through the same strict decoder
  -- every candidate does, rather than being trusted because a hand-built
  -- record re-encodes to itself, and the declared hash and the parsed
  -- prestate are compared against *that* decoded genesis. The prestate root
  -- check is the one this runner never made: without it the whole chain
  -- executes from a world its own genesis header does not commit to.
  -- The genesis block arrives in its fork's wire shape (three elements
  -- before Shanghai), while the envelope below holds the canonical
  -- four-element form; it is decoded under the genesis fork's rules and
  -- normalised through its own re-encoding, the same two stages every
  -- candidate block passes through. The fixed message is unchanged: a
  -- genesis that does not decode under its fork's rules was never a
  -- scorable verdict.
  let genesisBlock ← match rlpToBlockTypedAt genesisFork genesisRLP with
    | .ok ⟨block, _⟩ => pure block
    | .error _ => .throw "error : genesis RLP is not canonical block RLP"
  let genesisEnvelope ←
    (CanonicalBlock.ofRlp? (genesisBlock.toRlpItem.toBytes)).toIO
    "error : genesis RLP is not canonical block RLP"
  .guard (genesisEnvelope.headerHash = gbh_hash)
    s!"error : decoded genesis header hash does not match\n  \
       expected : {gbh_hash}\n  computed : {genesisEnvelope.headerHash}"
  let genesisStateRoot := genesisEnvelope.block.header.stateRoot
  -- The prestate's root is computed here, once, and the proof of the
  -- comparison is what builds the checked snapshot -- so nothing downstream
  -- recomputes it, and no unchecked genesis snapshot can be built at all.
  let preStateRoot := preState.root
  let genesisChecked ←
    if hnum : genesisEnvelope.block.header.number = 0 then
      if hcanon : preState.Canonical then
        if hroot : preStateRoot = genesisStateRoot then
          pure (CheckedBlockChain.ofGenesis genesisEnvelope preState
            chainId.toUInt64 hnum hcanon hroot)
        else
          .throw s!"error : genesis prestate root does not match the genesis \
            header\n  expected : {genesisStateRoot}\n  computed : {preStateRoot}"
      else
        .throw "error : genesis prestate is not a canonical world"
    else
      .throw s!"error : genesis block number = \
        {genesisEnvelope.block.header.number}, expected 0"

  let blockJsons ← json.find "blocks" >>= Lean.Json.toIOList
  pure (genesisChecked, chainId.toUInt64, blockJsons)

private structure FixtureFinalObservation where
  lastSnapshotFound : Bool
  lastExpected : U256
  lastComputed : Option U256 := none
  postSourceKind : Option FixturePostSource := none
  postExpected : Option U256 := none
  postComputed : Option U256 := none
  postRootChecked : Bool := false

/-- Shared original final assertions. The optional observer records the values
at the assertion site, including a partial failure, without recomputing roots. -/
private def verifyFixtureFinal (json : Lean.Json)
    (findLast : U256 → Except ImportFailure CheckedBlockChain)
    (observe : FixtureFinalObservation → IO Unit := fun _ => pure ()) : IO Unit := do
  let lastBlockHash ← json.find "lastblockhash" >>= Lean.Json.toIOU256
  let chain ← match findLast lastBlockHash with
    | .error failure => do
      observe { lastSnapshotFound := false, lastExpected := lastBlockHash }
      .throw failure.render
    | .ok chain => pure chain
  let lastBlockHash' := chain.tipHash
  let observedFinal : FixtureFinalObservation :=
    { lastSnapshotFound := true, lastExpected := lastBlockHash,
      lastComputed := some lastBlockHash', postComputed := some chain.stateRoot }
  observe observedFinal
  .guard
    (lastBlockHash = lastBlockHash')
    s!"error : last block hash does not match\n  expected : {lastBlockHash}\n  computed : {lastBlockHash'}"
  let (postStateRoot, source) ← getPostStateRootWithSource json
  let postStateRoot' := chain.stateRoot
  observe { observedFinal with
    postSourceKind := some source
    postExpected := some postStateRoot
    postRootChecked := postStateRoot == postStateRoot' }
  .guard
    (postStateRoot = postStateRoot')
    s!"error : end state root does not match\n  expected : {postStateRoot}\n  computed : {postStateRoot'}"

def runBlockchainStTest (spec : FixtureNetwork) : (Nat × String × Lean.Json) → IO Unit
  | ⟨idx, name, json⟩ => do
    .println s!"TEST NAME : {name}"
    .println s!"TEST INDEX : {idx}"
    let caseNetwork ← json.find "network" >>= Lean.Json.toIOString
    let (genesisChecked, chainId, blockJsons) ← prepareFixtureCase spec json
    let findLast : U256 → Except ImportFailure CheckedBlockChain ←
      match spec with
      | .scheduled scheduled => do
        let store ← processBlockJsons caseNetwork scheduled chainId (.init genesisChecked)
          blockJsons.putIndex
        pure (fun hash => store.findLast hash)
      | .arrowGlacierToParisAtTerminalTotalDifficulty => do
        let initial ← ((FixtureTerminalTotalDifficulty.init genesisChecked).mapError ImportFailure.render).toIO
        let store ← processTTDBlockJsons caseNetwork initial blockJsons.putIndex
        pure (fun hash => store.findLast hash)
    verifyFixtureFinal json findLast

/-! The explicit diagnostic policy serializes observations only. No field in
this report changes fork selection, checked import, expectation vocabulary or
strict mode. Hash custody belongs to the external evidence collector. -/

private def closureHash (hash : U256) : Lean.Json := .str ("0x" ++ hash.toHex)

private def closureOptHash : Option U256 → Lean.Json
  | none => .null
  | some hash => closureHash hash

/-- Diagnostic syntax only: each pipe alternative is an ASCII dotted
identifier, [A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*, exactly as the collector checks.
This does not recognize an identity or change the ordinary strict parser. -/
private def closureExpected (raw : Option Lean.Json) : FixtureClosure.Expected :=
  match raw with
  | none => .absent
  | some (.str text) =>
    let lexical := (text.splitOn FixtureException.delimiter).all fun token =>
      (token.splitOn ".").all fun component =>
        !component.isEmpty && component.toList.all (fun c => c.isAlphanum || c == '_')
    let parsed := FixtureException.parseExpectation text
    if !lexical then
      .malformed (match parsed with
        | .error detail => detail
        | .ok _ => "expectException alternatives must be ASCII dotted identifiers")
    else match parsed with
      | .ok expected => .known expected
      | .error detail => .unknown detail
  | some _ => .malformed "expectException must be a JSON string"

private def closureSelectedExpected (selected : FixtureExpectationSelection) :
    FixtureClosure.Expected :=
  match selected.selectionError with
  | some error => .malformed error.detail
  | none => closureExpected (selected.selected.map Prod.snd)

private def closureSelectionJson (selected : FixtureExpectationSelection) : Lean.Json :=
  let entries (fields : List (String × Lean.Json)) : Lean.Json :=
    .arr ((fields.map fun (key, value) =>
      Lean.Json.mkObj [("key", .str key), ("value", value)]).toArray)
  .mkObj [("case_network", .str selected.caseNetwork),
    ("fields", entries selected.fields), ("applicable", entries selected.applicable),
    ("present", .bool (!selected.applicable.isEmpty)),
    ("selected_key", match selected.selected with
      | none => .null
      | some (key, _) => .str key),
    ("raw", (selected.selected.map Prod.snd).getD .null),
    ("selection_error", match selected.selectionError with
      | none => .null
      | some error => .mkObj [("tag", .str error.tag), ("detail", .str error.detail)])]

private def closureExpectedJson : FixtureClosure.Expected → Lean.Json
  | .absent => .mkObj [("status", .str "absent"), ("canonical", .null), ("detail", .null)]
  | .known expected => .mkObj [("status", .str "known"),
      ("canonical", .arr ((expected.map (fun e => Lean.Json.str e.toString)).toArray)),
      ("detail", .null)]
  | .unknown detail => .mkObj [("status", .str "unknown"), ("canonical", .null),
      ("detail", .str detail)]
  | .malformed detail => .mkObj [("status", .str "malformed"), ("canonical", .null),
      ("detail", .str detail)]

private def closureIdentityString : FixtureClosure.Identity → String
  | .notApplicable => "notApplicable"
  | .matched => "matched"
  | .unparsedExpected => "unparsedExpected"
  | .unmappedActual => "unmappedActual"
  | .mismatch => "mismatch"
  | .malformedExpected => "malformedExpected"

/-- Existing constructor-derived reason tags, never rendered-message parsing. -/
private def closureRejectionTag : BlockRejection → String
  | .transaction reason => "BlockRejection.transaction." ++ reason.tag
  | .block reason => "BlockRejection.block." ++ reason.tag
  | .decode reason => "BlockRejection.decode." ++ reason.tag
  | .senderRecovery (.invalidSignature _) => "BlockRejection.senderRecovery.invalidSignature"
  | .senderRecovery (.pointCompression _) => "BlockRejection.senderRecovery.pointCompression"
  | .senderRecovery (.value _) => "BlockRejection.senderRecovery.value"

private def closureFailureTag : ImportFailure → String
  | .context _ => "ImportFailure.context"
  | .support _ => "ImportFailure.support"
  | .harness _ => "ImportFailure.harness"
  | .internal (.assertion _) => "ImportFailure.internal.assertion"
  | .internal (.invariant _) => "ImportFailure.internal.invariant"
  | .vm _ => "ImportFailure.vm"

/-- Typed observations are rendered only at the JSON boundary. No rendered
name or human detail is carried into evaluation or scoring. -/
private inductive ClosureActual where
  | notEvaluated
  | operational (failure : ImportFailure)
  | rejected (reason : BlockRejection)
  | imported

private inductive ClosureDisposition where
  | notEvaluated | unchanged | insertCheckedChild

private def closureCandidateJson (idx : Nat) (selected : FixtureExpectationSelection)
    (expected : FixtureClosure.Expected) (rawHex : String) (reached : Bool)
    (actual : ClosureActual) (identity : FixtureClosure.Identity)
    (disposition : ClosureDisposition) (decodedParent : Option U256 := none)
    (parent : Option CheckedBlockChain := none) : Lean.Json :=
  let (channel, tag, canonical, detail) : String × Lean.Json × Lean.Json × Lean.Json :=
    match actual with
    | .notEvaluated => ("not_evaluated", Lean.Json.null, .null, match expected with
        | .malformed detail => .str detail
        | _ => .null)
    | .operational failure => ("operational", .str (closureFailureTag failure), .null,
        .str failure.render)
    | .rejected reason => ("candidate_rejected", .str (closureRejectionTag reason),
        match FixtureException.ofBlockRejection reason with
        | none => .null
        | some exception => .str exception.toString, .str reason.render)
    | .imported => ("imported", .str "ImportOutcome.inl", .null, .null)
  .mkObj [
    ("original_block_index", Lean.toJson idx), ("rlp_hex", .str rawHex),
    ("expectation", closureSelectionJson selected),
    ("expected_parse", closureExpectedJson expected),
    ("reached", .bool reached), ("evaluation_engine", .str "shared_checked_evaluator"),
    ("actual_channel", .str channel), ("actual_typed_tag", tag),
    ("actual_canonical", canonical),
    ("identity_status", .str (closureIdentityString identity)),
    ("state_disposition", .str (match disposition with
      | .notEvaluated => "not_evaluated"
      | .unchanged => "unchanged"
      | .insertCheckedChild => "insert_checked_child")),
    ("decoded_parent_hash", closureOptHash decodedParent),
    ("resolved_checked_parent", match parent with
      | none => .null
      | some checked => .mkObj [("tip_hash", closureHash checked.tipHash),
          ("state_root", closureHash checked.stateRoot)]),
    ("actual_detail", detail)]

private def closureOriginalRlp (blockJson : Lean.Json) : String :=
  (blockJson.find? "rlp" >>= Lean.Json.toString?).getD ""

private def closureUnreached (caseNetwork : String) (block : Nat × Lean.Json) : Lean.Json :=
  let selected := readFixtureExpectation caseNetwork block.2
  closureCandidateJson block.1 selected (closureSelectedExpected selected)
    (closureOriginalRlp block.2) false
    .notEvaluated .notApplicable .notEvaluated

private structure ClosureStep (σ : Type) where
  store : σ
  row : Lean.Json
  mayContinue : Bool
  strictAccepted : Bool

/-- A single candidate is evaluated once. IO faults abort; typed behavioral
agreement is the only continuation rule. The immutable next store is adopted
only for an expected-valid checked import. -/
private def closureCandidateStep {σ : Type}
    (caseNetwork : String)
    (evaluate : σ → Bytes → FixtureObserved (CheckedBlockChain × σ))
    (store : σ) (idx : Nat) (blockJson : Lean.Json) : IO (ClosureStep σ) := do
  let selected := readFixtureExpectation caseNetwork blockJson
  let expected := closureSelectedExpected selected
  if let .malformed detail := expected then
    .println s!"IDENTITY CLOSURE BLOCK #{idx} malformed expectation: {detail}"
    return ⟨store, closureCandidateJson idx selected expected (closureOriginalRlp blockJson)
      false .notEvaluated .malformedExpected .notEvaluated, false, false⟩
  let captured ← IO.mkRef (none : Option (FixtureObserved (CheckedBlockChain × σ)))
  let capturedRaw ← IO.mkRef (none : Option Bytes)
  try
    let raw ← blockJson.find "rlp" >>= Lean.Json.toIOBytes
    capturedRaw.set (some raw)
    let observed := evaluate store raw
    captured.set (some observed)
    let observed ← match observed.outcome with
      | .ok (.inr reason) => do
        let refined ← refineBlockAccessListRejection blockJson raw reason
        pure { observed with outcome := .ok (.inr refined) }
      | _ => pure observed
    let score := FixtureClosure.score expected observed.outcome
    let actual := match observed.outcome with
      | .error failure => ClosureActual.operational failure
      | .ok (.inr reason) => .rejected reason
      | .ok (.inl _) => .imported
    let (next, disposition) := match expected, observed.outcome with
      | .absent, .ok (.inl (_, next)) => (next, ClosureDisposition.insertCheckedChild)
      | _, _ => (store, .unchanged)
    let row := closureCandidateJson idx selected expected ("0x" ++ raw.toHex) true actual
      score.identity disposition observed.decodedParentHash observed.parent
    return ⟨next, row, score.mayContinue, score.strictAccepted⟩
  catch error =>
    let observed? ← captured.get
    let raw? ← capturedRaw.get
    let failure := ImportFailure.harness (.text error.toString)
    .println s!"IDENTITY CLOSURE BLOCK #{idx} operational failure: {failure.render}"
    let row := closureCandidateJson idx selected expected
      (raw?.map (fun raw => "0x" ++ raw.toHex) |>.getD (closureOriginalRlp blockJson))
      observed?.isSome (.operational failure) .notApplicable
      .unchanged (observed?.bind (·.decodedParentHash)) (observed?.bind (·.parent))
    return ⟨store, row, false, false⟩

private structure ClosureFold (σ : Type) where
  store : σ
  rows : List Lean.Json
  complete : Bool
  strictAccepted : Bool

private def processClosureBlocks {σ : Type}
    (caseNetwork : String)
    (evaluate : σ → Bytes → FixtureObserved (CheckedBlockChain × σ)) (store : σ) :
    List (Nat × Lean.Json) → IO (ClosureFold σ)
  | [] => pure ⟨store, [], true, true⟩
  | (idx, blockJson) :: rest => do
    let chainname := (blockJson.find? "chainname" >>= Lean.Json.toString?).getD "default"
    .println s!"BLOCK INDEX : {idx}"
    .println s!"CHAIN NAME : {chainname}"
    let step ← closureCandidateStep caseNetwork evaluate store idx blockJson
    if step.mayContinue then
      let result ← processClosureBlocks caseNetwork evaluate step.store rest
      return ⟨result.store, step.row :: result.rows, result.complete,
        step.strictAccepted && result.strictAccepted⟩
    else
      return ⟨store, step.row :: rest.map (closureUnreached caseNetwork), false, false⟩

private def closureFinalJson (check : FixtureFinalObservation) : Lean.Json :=
  .mkObj [("last_snapshot_found", .bool check.lastSnapshotFound),
    ("lastblockhash_expected", closureHash check.lastExpected),
    ("lastblockhash_computed", closureOptHash check.lastComputed),
    ("post_source_kind", match check.postSourceKind with
      | none => .null
      | some .postState => .str "postState"
      | some .postStateHash => .str "postStateHash"),
    ("post_root_expected", closureOptHash check.postExpected),
    ("post_root_computed", closureOptHash check.postComputed),
    ("post_root_checked", .bool check.postRootChecked)]

/-- Per-case failures are retained as failures and cannot suppress independent
later selected cases. Only the explicit diagnostic mode catches them here. -/
private def runClosureCase (spec : FixtureNetwork) (case : Nat × String × Lean.Json) :
    IO (Lean.Json × Bool) := do
  let (idx, name, json) := case
  .println s!"TEST NAME : {name}"
  .println s!"TEST INDEX : {idx}"
  let caseNetwork ← json.find "network" >>= Lean.Json.toIOString
  let genesisDone ← IO.mkRef false
  let rows ← IO.mkRef ([] : List Lean.Json)
  let final ← IO.mkRef (none : Option FixtureFinalObservation)
  let completed ← IO.mkRef false
  let strict ← IO.mkRef false
  let originals := ((json.find? "blocks").bind fun value => match value with
    | .arr values => some values.toList
    | _ => none).getD []
  try
    let (genesisChecked, chainId, blockJsons) ← prepareFixtureCase spec json
    let (findLast, traversalComplete, strictScores) ← match spec with
      | .scheduled scheduled => do
        let initial := ChainStore.init genesisChecked
        genesisDone.set true
        let result ← processClosureBlocks caseNetwork (evaluateScheduledStore scheduled chainId)
          initial blockJsons.putIndex
        rows.set result.rows
        pure ((fun hash => result.store.findLast hash), result.complete, result.strictAccepted)
      | .arrowGlacierToParisAtTerminalTotalDifficulty => do
        let initial ← ((FixtureTerminalTotalDifficulty.init genesisChecked).mapError ImportFailure.render).toIO
        genesisDone.set true
        let result ← processClosureBlocks caseNetwork evaluateTTDStore initial blockJsons.putIndex
        rows.set result.rows
        pure ((fun hash => result.store.findLast hash), result.complete, result.strictAccepted)
    if traversalComplete then
      verifyFixtureFinal json findLast (fun observed => final.set (some observed))
      completed.set true
      strict.set strictScores
  catch error =>
    .println s!"IDENTITY CLOSURE CASE {name} failure: {error.toString}"
  let observedRows ← rows.get
  let allRows := if observedRows.isEmpty then
    originals.putIndex.map (closureUnreached caseNetwork) else observedRows
  let finalCheck ← final.get
  let report := Lean.Json.mkObj [("case_key", .str name),
    ("original_case_index_sorted_keys", Lean.toJson idx),
    ("network", (json.find? "network").getD .null),
    ("genesis_checks_complete", .bool (← genesisDone.get)),
    ("case_complete", .bool (← completed.get)),
    ("candidates", .arr allRows.toArray),
    ("final_assertions", (finalCheck.map closureFinalJson).getD .null)]
  pure (report, ← strict.get)

/-- The fixture network labels this build can actually run.

The exact TTD fixture label is separate from ordinary protocol schedules.
For scheduled labels, rule 2 of the selection model below is unchanged: a label
must parse to a `NetworkSpec` and name a usable schedule. A transition that
activates at genesis or runs the fork chain backwards determines no unambiguous
fork at every block, so no chain can run it. That is the answer `--network` has
always given such a label; it is applied here to the labels fixtures carry as
well, so both come from one definition of "supported". -/
def supportedSpec? (label : String) : Option FixtureNetwork := do
  let spec ← FixtureNetwork.ofString? label
  match spec with
  | .arrowGlacierToParisAtTerminalTotalDifficulty | .scheduled (.static _) => return spec
  | .scheduled (.transition t) =>
    match (ChainConfig.mk 0 t.activations).validate with
    | .ok _ => return spec
    | .error _ => none

/-- The `--network` label the user asked for, as a supported spec.

This differs from `supportedSpec?` only in what it does with a rejection: a
label the user typed is a command-line mistake and is reported as one, naming
the label and the supported alternatives, rather than quietly selecting
nothing. The two rejection reasons stay distinct -- an unknown label and a
schedule that parses but is unusable are different mistakes.

The `0` chain ID is a placeholder: `ChainConfig.validate` never reads
`chainId`, so it is not a second, independently-chosen chain identity. The
actual chain ID is read per fixture and threaded by `evaluateFixtureBlock`. -/
def requireSupportedSpec (label : String) : IO FixtureNetwork := do
  let some spec := FixtureNetwork.ofString? label
    | .throw
        s!"error : unknown --network label {repr label}; declared labels are \
           {Fork.all.map Fork.toString} and transitions of the form \
           <fork>To<fork>AtTime<seconds> or <fork>To<fork>At<block>. Of \
           those, this build runs {Fork.supported.map Fork.toString}; fixture \
           mode also supports ArrowGlacierToParisAtDiffC0000"
  if let .scheduled (.transition t) := spec then
    IO.ofExcept ((ChainConfig.mk 0 t.activations).validate.mapError
      ChainContextError.render)
  return spec

/-- A requested label retained together with the supported spec its parser
resolved. Filtering uses that spec; diagnostic JSON preserves the supplied label. -/
structure FixtureNetworkSelection where
  rawLabel : String
  spec : FixtureNetwork

/-- Every filter a fixture run can carry, plus the positional arguments seen.

Each filter field is limitative: it can only remove cases from the selection,
never add one. `paths` is not a filter -- it collects the non-option arguments
so that options may appear before or after the fixture path, and `main` can
report "exactly one file" as its own error rather than as an unknown option. It
is accumulated in reverse, as the parser prepends. -/
structure FixtureOptions where
  network : Option FixtureNetworkSelection := none
  testIndex : Option Nat := none
  includes : List String := []
  excludes : List String := []
  paths : List String := []
  identityClosure : Option System.FilePath := none

/-- The case's own network spec, if the case survives every filter.

The selection model is three rules, and this function is the first two of them:

1. every user-supplied filter is limitative -- `--network`, `--name`,
   `--notName` and `--index` can only carve the selection down;
2. the selection is *always* intersected with what this build supports,
   `--network` given or not, so a file whose cases predate Prague contributes
   its supported ones and nothing more;
3. `runTestFile` requires what remains to be nonempty.

There is deliberately no default fork. The spec returned is the one the case's
own `network` label names, so each selected case runs under its own rules and
nothing downstream falls back to a hardcoded one. -/
def fixtureCaseSpec? (o : FixtureOptions) :
    (Nat × String × Lean.Json) → IO (Option FixtureNetwork)
  | ⟨idx, name, json⟩ => do
    if let some specIdx := o.testIndex then
      if specIdx ≠ idx then return none
    if ¬ (o.includes.isEmpty ∨ name ∈ o.includes) then
      return none
    if name ∈ o.excludes then
      return none
    let label ← json.find "network" >>= Lean.Json.toIOString
    let some spec := supportedSpec? label | return none
    if let some requested := o.network then
      if spec ≠ requested.spec then return none
    return some spec

/-- One fixture case's declared `network` label, for reporting. -/
def fixtureCaseNetwork : (Nat × String × Lean.Json) → IO String
  | ⟨_, _, json⟩ => json.find "network" >>= Lean.Json.toIOString

/-- The fixture format a case declares, when it declares one.

EEST fills one test into sibling trees -- `blockchain_tests`,
`blockchain_tests_engine`, `blockchain_tests_engine_x`, `state_tests` and
`transaction_tests` -- under a single file name, and every case records the
tree it came from in `_info.fixture-format`. This runner consumes
`blockchain_test`; the others describe a different consumer and share almost
none of the shape it reads.

A case declaring no format is passed through. The field is EEST's, so a
hand-written or third-party fixture may omit it and still be readable if its
shape is right. This narrows a bad diagnostic; it does not add a requirement.
Every case in both installed corpora carries the field. -/
def fixtureCaseFormat? : (Nat × String × Lean.Json) → Option String
  | ⟨_, _, json⟩ =>
    match json.find? "_info" >>= Lean.Json.find? "fixture-format" with
    | some (.str fmt) => some fmt
    | _ => none

/-- The `blockchain_tests` sibling of a path inside another EEST fixture tree.

Since the trees agree on every path component but their root, the runnable
copy of a wrong-tree path is that path with the root swapped, and naming it
beats describing it. A path carrying no such component -- a file copied out of
the tree, which is how this mistake is most often made -- has nothing to
rewrite, and the caller names the tree instead.

The candidates are ordered longest-first so that a `blockchain_tests_engine_x`
path is not mistaken for a `blockchain_tests_engine` one; the surrounding
slashes already prevent it, and the order keeps that from resting on them. -/
def blockchainTestSibling? (path : String) : Option String :=
  ["blockchain_tests_engine_x", "blockchain_tests_engine", "transaction_tests",
   "state_tests"].findSome? fun tree =>
    let rewritten := path.replace s!"/{tree}/" "/blockchain_tests/"
    if rewritten == path then none else some rewritten

private def selectFixtureCases (o : FixtureOptions) (path : String) :
    IO (List (FixtureNetwork × (Nat × String × Lean.Json))) := do
  .println "\n================================================================\n"
  .println s!"TEST FILE : {path}\n"
  let rb ← readJsonFile path >>= Lean.Json.toIOTreeMap
  let js := rb.toArray.toList.putIndex
  -- Rule 0, and the first thing a new user hits. EEST ships the same test
  -- under one name in five sibling trees and only `blockchain_tests` is this
  -- runner's, so a wrong-tree file is the likeliest way to arrive here. It
  -- used to surface as a missing JSON key -- `network` for a state test,
  -- `genesisRLP` for an engine one, and the engine case only after a header
  -- that had already announced selected cases, which reads like a real run
  -- failing. Neither names the actual mistake, and no filter can repair it:
  -- `--network` selects among cases, and these cases are not this shape. So
  -- refuse the file before reading one field that assumes the shape.
  let declared := (js.filterMap fixtureCaseFormat?).eraseDups
  let foreign := declared.filter (· ≠ "blockchain_test")
  .guard foreign.isEmpty
    s!"ERROR : {path} holds {foreign} cases, and jaune runs blockchain_test \
       fixtures. EEST fills one test into sibling trees under a single file \
       name, so the file to run is its blockchain_tests copy{
         match blockchainTestSibling? path with
         | some sibling => s!" -- here, {sibling}"
         | none => ""}"
  let labels ← js.mapM fixtureCaseNetwork
  let supported := labels.filter (fun l => (supportedSpec? l).isSome)
  let tagged ← js.mapM fun c => do
    return (← fixtureCaseSpec? o c).map (fun spec => (spec, c))
  let selected := tagged.filterMap id
  .println s!"NETWORKS : {(selected.map (fun p => p.fst.toString)).eraseDups}"
  .println s!"SELECTED CASES : {selected.length}"
  .println s!"SKIPPED CASES : {js.length - selected.length}"
  -- Rule 3. The three ways to arrive at an empty selection are different
  -- mistakes and are reported as different ones: a file with no cases at all
  -- is malformed, a file with no supported case is out of scope for this
  -- build, and a file whose supported cases were all filtered away is a
  -- command-line error. Folding them together is what made the old message
  -- blame a `--network Prague` the user never passed.
  .guard (¬ js.isEmpty)
    s!"ERROR : {path} holds no cases; an empty fixture file is a corpus error, \
       never a vacuous pass"
  .guard (¬ supported.isEmpty)
    s!"ERROR : no case in {path} runs at a network this build supports; the \
       file's labels are {labels.eraseDups}, and the supported labels are \
       {Fork.supported.map Fork.toString}, transitions between them, and the exact \
       fixture label ArrowGlacierToParisAtDiffC0000"
  .guard (¬ selected.isEmpty)
    s!"ERROR : the filters select no case in {path}; {supported.length} of its \
       {js.length} cases run at a supported network, with labels \
       {supported.eraseDups}"
  pure selected

/-- Publish a complete JSON file atomically without overwriting any existing
path. The sibling temp is exclusively created; hardLink itself is no-clobber. -/
private def writeClosureReport (reportPath : System.FilePath) (report : Lean.Json) : IO Unit := do
  let nonce ← IO.monoNanosNow
  let temporary : System.FilePath := reportPath.toString ++ s!".tmp-{nonce}"
  IO.FS.withFile temporary .writeNew fun handle => do
    try
      handle.putStr (report.pretty ++ "\n")
      handle.flush
      IO.FS.hardLink temporary reportPath
    finally
      IO.FS.removeFile temporary

def runTestFile (o : FixtureOptions) (path : String) : IO Unit := do
  match o.identityClosure with
  | none =>
    let selected ← selectFixtureCases o path
    let _ ← selected.mapM (fun p => runBlockchainStTest p.fst p.snd)
    pure ()
  | some reportPath =>
    .guard ((path : System.FilePath).isAbsolute && reportPath.isAbsolute)
      "error : --identity-closure requires absolute input and report paths"
    .guard (path ≠ reportPath.toString) "error : --identity-closure report must differ from input"
    .guard (!(← reportPath.pathExists))
      "error : --identity-closure report must not already exist"
    let selected ← selectFixtureCases o path
    let results ← selected.mapM (fun p => runClosureCase p.fst p.snd)
    let report := Lean.Json.mkObj [
      ("schema", .str "jaune-original-identity-closure-v2"), ("input_path", .str path),
      ("network_filter", .str ((o.network.map (·.rawLabel)).getD "")),
      ("cases", .arr ((results.map Prod.fst).toArray))]
    writeClosureReport reportPath report
    if !(results.all Prod.snd) then IO.Process.exit 1

/-- Parse the fixture-mode options.

Unknown options are refused rather than reinterpreted. Before this existed any
token the option scanners did not recognise fell through to be treated as a
path or silently dropped, so a misspelled `--netwrok Prague` ran the default
fork without a word and a second `--network` was discarded.

`--network` is not repeatable: it is a filter, and a case carries exactly one
network, so a second one could only ever select nothing. An arity error reports
that far better than an empty selection would. `--name` and `--notName` do
repeat -- they accumulate within their own dimension, which stays limitative
because the dimension as a whole still only removes cases. -/
def parseFixtureOptions : FixtureOptions → List String → IO FixtureOptions
  | o, [] => do
    if o.identityClosure.isSome then
      .guard o.network.isSome "error : --identity-closure requires explicit --network"
      .guard (o.testIndex.isNone && o.includes.isEmpty && o.excludes.isEmpty)
        "error : --identity-closure forbids --name, --notName and --index"
    return o
  | o, "--identity-closure" :: report :: rest => do
    .guard (!o.identityClosure.isSome) "error : --identity-closure given more than once"
    .guard (!report.isEmpty && !report.startsWith "-")
      "error : --identity-closure takes a report path"
    parseFixtureOptions { o with identityClosure := some (report : System.FilePath) } rest
  | _, "--identity-closure" :: [] =>
    .throw "error : --identity-closure takes a report path"
  | o, "--network" :: label :: rest => do
    if o.network.isSome then
      .throw
        s!"error : --network given more than once; a case has exactly one \
           network, so a second one can only select nothing"
    parseFixtureOptions { o with network := some ⟨label, ← requireSupportedSpec label⟩ } rest
  | o, "--name" :: name :: rest =>
    parseFixtureOptions { o with includes := name :: o.includes } rest
  | o, "--notName" :: name :: rest =>
    parseFixtureOptions { o with excludes := name :: o.excludes } rest
  | o, "--index" :: idx :: rest => do
    let some n := idx.toNat?
      | .throw s!"error : --index expects a natural number, got {repr idx}"
    parseFixtureOptions { o with testIndex := some n } rest
  | o, arg :: rest => do
    -- Anything left that looks like an option is either misspelled or missing
    -- its argument; anything else is a positional. Testing the shape here is
    -- what keeps a typo from being silently reinterpreted as a file path.
    if arg.startsWith "-" then
      .throw
        s!"error : unknown or incomplete option {repr arg}; run with --help \
           for usage"
    parseFixtureOptions { o with paths := arg :: o.paths } rest

def getNetwork : List String → Option String
  | "--network" :: network :: _ => some network
  | _ :: opts => getNetwork opts
  | [] => none

/-- Resolve `--network` to a supported protocol fork.

Strict by construction: the label must be one this build knows, and an
unrecognised one aborts rather than quietly running Prague. Omitting the option
still means Prague, which is what every committed gate passes explicitly.

This is the *static* resolution, used where only one rule set can apply -- a
precompile vector file runs at one fork, so a transition label is an error
here rather than an ambiguity. -/
def getFork (opts : List String) : IO Fork :=
  match getNetwork opts with
  | none => .ok .prague
  | some label =>
    match Fork.ofString? label with
    | some f => .ok f
    | none =>
      .throw
        s!"error : unknown --network label {repr label}; declared labels are \
           {Fork.all.map Fork.toString}, of which this build runs \
           {Fork.supported.map Fork.toString}"

def processVector (fork : Fork) (adr : Address) : (Nat × Lean.Json) → IO Bool
  | ⟨idx, json⟩ => do
    let name ← (json.find? "Name" >>= Lean.Json.toString?).toIO s!"missing Name at index {idx}"
    let inputStr ← (json.find? "Input" >>= Lean.Json.toString?).toIO s!"missing Input for {name}"
    let input ← (Hex.toBytes <| removeHexPrefix inputStr).toIO s!"invalid Input hex for {name}"
    let isPositive := (json.find? "Expected").isSome
    let expected? ← if isPositive then
        let expStr ← (json.find? "Expected" >>= Lean.Json.toString?).toIO s!"missing Expected for {name}"
        some <$> (Hex.toBytes <| removeHexPrefix expStr).toIO s!"invalid Expected hex for {name}"
      else pure none
    let gas ← if isPositive then
        let g ← (json.find? "Gas").toIO s!"missing Gas for {name}"
        let gs := toString g
        (String.toNat? gs).toIO s!"invalid Gas for {name}"
      else pure 0
    let res := Precompile.run { calldata := input, gasLeft := 0xffffffffffff, fork } adr
    match expected? with
    | some expected =>
      match res with
      | .ok cost output =>
        if cost == gas && output == expected then
          .println s!"PASS\t{name}"
          return true
        else
          .println s!"FAIL\t{name}\t(expected out={expected.toHex} gas={gas}, got out={output.toHex} gas={cost})"
          return false
      | .error err _ =>
        .println s!"FAIL\t{name}\t(expected out={expected.toHex}, got error {err.render})"
        return false
    | none =>
      match res with
      | .error _ _ =>
        .println s!"PASS\t{name}"
        return true
      | .ok _ output =>
        .println s!"FAIL\t{name}\t(expected error, got ok out={output.toHex})"
        return false

/-- Run one precompile vector file at `addr` under `f`'s rules.

The activation check is part of the gate, not a convenience: a vector file
listed against a fork whose rules do not carry its address is a manifest
error, and reporting it as such is what stops a fork-gated precompile from
being silently exercised under a fork that does not have it. -/
def runVectorFile (f : Fork) (addr : Address) (path : String) : IO Bool := do
  let rules ← IO.ofExcept (f.rules.mapError SupportError.render)
  if ¬ rules.isPrecompile addr then
    IO.println
      s!"RED — vectors: no precompile is active at {addr.toHex} under {f}"
    return false
  let rb ← readJsonFile path >>= Lean.Json.toIOList
  let js := rb.putIndex
  let results ← js.mapM (processVector f addr)
  let mut passes := 0
  for pass in results do
    if pass then passes := passes + 1
  let total := results.length
  -- `passes == total` is vacuously true at zero cases, so a file that parses to
  -- an empty list would otherwise report a green verdict over nothing at all.
  -- That is the permissive oracle this gate exists to prevent: an empty vector
  -- file means the manifest and the corpus disagree, not that there is nothing
  -- to check.
  if total == 0 then
    IO.println
      s!"RED — vectors: 0/0 PASS, target not met: {path} holds no cases; an empty vector file is a manifest error, never a vacuous pass"
    return false
  if passes == total then
    .println s!"OK — vectors: {passes}/{total} PASS"
    return true
  else
    .println s!"RED — vectors: {passes}/{total} PASS, target not met"
    return false

def Lean.Json.toIoU256Vectors (j : Lean.Json) : IO (List Lean.Json) :=
  match j with
  | .obj o => (o.get? "vectors").toIO "u256 vector file has no vectors array" >>= Lean.Json.toIOList
  | .arr _ => Lean.Json.toIOList j -- accepted for simple external differential files
  | _ => IO.throw "u256 vector file must be an object or array"

def b256VectorResult (op : String) (xs : List U256) : Option U256 :=
  match op, xs with
  | "add", [x, y] => some (x + y)
  | "sub", [x, y] => some (x - y)
  | "mul", [x, y] => some (x * y)
  | "div", [x, y] => some (x / y)
  | "mod", [x, y] => some (x % y)
  | "sdiv", [x, y] => some (U256.sdiv x y)
  | "smod", [x, y] => some (U256.smod x y)
  | "addmod", [x, y, z] => some (U256.addmod x y z)
  | "mulmod", [x, y, z] => some (U256.mulmod x y z)
  | "exp", [x, y] => some (x ^ y)
  | "signextend", [x, y] => some (U256.signextend x y)
  | "lt", [x, y] => some (U256.ltCheck x y)
  | "gt", [x, y] => some (U256.gtCheck x y)
  | "slt", [x, y] => some (U256.sltCheck x y)
  | "sgt", [x, y] => some (U256.sgtCheck x y)
  | "eq", [x, y] => some (U256.eqCheck x y)
  | "iszero", [x] => some (U256.eqCheck x 0)
  | "and", [x, y] => some (x &&& y)
  | "or", [x, y] => some (x ||| y)
  | "xor", [x, y] => some (x ^^^ y)
  | "not", [x] => some (~~~ x)
  | "byte", [x, y] => some (List.getD y.toBytes x.toNat 0).toU256
  | "shl", [x, y] => some (y <<< x.toNat)
  | "shr", [x, y] => some (y >>> x.toNat)
  | "sar", [x, y] => some (U256.arithmeticShiftRight y x.toNat)
  | "codec", [x] => some x.toBytes.toU256
  | "bytecount", [x] => some x.significantByteCount.toU256
  | "exp_gas", [x] => some (Gas.exp + Gas.expByte * x.significantByteCount).toU256
  | _, _ => none

def processU256Vector : (Nat × Lean.Json) → IO Bool
  | ⟨idx, json⟩ => do
    let op ← (json.find? "op" >>= Lean.Json.toString?).toIO s!"u256 vector {idx}: missing op"
    let argsJ ← (json.find? "args").toIO s!"u256 vector {idx}: missing args" >>= Lean.Json.toIOList
    let expectedJ ← (json.find? "expected").toIO s!"u256 vector {idx}: missing expected"
    let expected ← match expectedJ with
      | .str _ => Lean.Json.toIOU256 expectedJ
      | _ => do
        let n ← (String.toNat? (toString expectedJ)).toIO s!"u256 vector {idx}: invalid numeric expected"
        pure n.toU256
    let actual? ← match op with
      | "keccak" => match argsJ with
        | [arg] => pure (some ((← Lean.Json.toIOBytes arg).keccak))
        | _ => pure none
      | "keccak_ba" => match argsJ with
        | [arg] => do
          let bs ← Lean.Json.toIOBytes arg
          pure (some (ByteArray.keccak 0 bs.length ⟨bs.toArray⟩))
        | _ => pure none
      | "ofB8L" => match argsJ with
        | [arg] => pure (some (Bytes.toU256 (← Lean.Json.toIOBytes arg)))
        | _ => pure none
      | _ => pure (b256VectorResult op (← argsJ.mapM Lean.Json.toIOU256))
    match actual? with
    | some actual =>
      if actual = expected then IO.println s!"PASS\t{idx}\t{op}"; return true
      else IO.println s!"FAIL\t{idx}\t{op}\texpected={expected.toHex}\tactual={actual.toHex}"; return false
    | none => IO.println s!"FAIL\t{idx}\t{op}\tunknown op or arity"; return false

def runU256VectorFile (path : String) : IO Bool := do
  let js ← readJsonFile path >>= Lean.Json.toIoU256Vectors
  let results ← js.putIndex.mapM processU256Vector
  let passes := results.count true
  -- Same vacuous-pass hole as runVectorFile, same answer.
  if results.length == 0 then
    IO.println
      s!"RED — u256: 0/0 PASS, target not met: {path} holds no cases; an empty vector file is a manifest error, never a vacuous pass"
    return false
  if passes == results.length then
    IO.println s!"OK — u256: {passes}/{results.length} PASS"; return true
  else
    IO.println s!"RED — u256: {passes}/{results.length} PASS, target not met"; return false

-- Step-7 fake-exponential differential mode: every case carries the expected
-- value the pinned EELS `taylor_exponential` computed (see
-- scripts/gen-fake-exp-vectors.py); the binary evaluates the total `fakeExp`.
-- All four fields are decimal strings, so the grid is not bounded by B256.
def processFakeExponentialVector : (Nat × Lean.Json) → IO Bool
  | ⟨idx, json⟩ => do
    let get : String → IO Nat := fun field => do
      let s ← (json.find? field >>= Lean.Json.toString?).toIO
        s!"fake-exp vector {idx}: missing or non-string {field}"
      (String.toNat? s).toIO s!"fake-exp vector {idx}: non-decimal {field}"
    let fac ← get "factor"
    let num ← get "numerator"
    let den ← get "denominator"
    let expected ← get "expected"
    let actual := fakeExponential fac num den
    if actual = expected then
      IO.println s!"PASS\t{idx}\tfakeExp {fac} {num} {den}"
      return true
    else
      IO.println
        s!"FAIL\t{idx}\tfakeExp {fac} {num} {den}\texpected={expected}\tactual={actual}"
      return false

def runFakeExponentialVectorFile (path : String) : IO Bool := do
  -- Same {"vectors": [...]} envelope as the U256 oracle file.
  let js ← readJsonFile path >>= Lean.Json.toIoU256Vectors
  let results ← js.putIndex.mapM processFakeExponentialVector
  let passes := results.count true
  -- Same vacuous-pass hole as runVectorFile, same answer.
  if results.length == 0 then
    IO.println
      s!"RED — fake-exp: 0/0 PASS, target not met: {path} holds no cases; an empty vector file is a manifest error, never a vacuous pass"
    return false
  if passes == results.length then
    IO.println s!"OK — fake-exp: {passes}/{results.length} PASS"; return true
  else
    IO.println s!"RED — fake-exp: {passes}/{results.length} PASS, target not met"
    return false

/-- The usage text.

The label lists are rendered from `Fork.all`, `Fork.supported`, and a
constructed `ForkTransition`, not written out by hand, so this text cannot
drift from what the build actually does -- which is exactly how the README's
fork list came to disagree with the binary. The declared and runnable sets are
printed separately because they answer different questions -- what this build
parses against what it will also run. The sets currently coincide; keeping
both projections explicit preserves the distinction if a declared fork is
not yet runnable in a future build. The guard beside `Fork.supported` pins
the runnable list. -/
def usage : String :=
  s!"usage:
  jaune <fixture.json> [--network <label>] [--name <case>] \
[--notName <case>] [--index <n>]
  jaune <fixture.json> --network <label> --identity-closure <report.json>
  jaune t8n [options] --state.fork <label>
  jaune --vectors <address> <file.json> [--network <fork>]
  jaune --rules <fork>
  jaune --mainnet-schedule
  jaune --u256 <file.json>
  jaune --fake-exp <file.json>
  jaune --jumpdest-control <seed> <blobs> <size>
  jaune --version
  jaune --help

{T8n.usage}

Runs one blockchain-test fixture file. EEST fills one test into sibling trees
-- blockchain_tests, blockchain_tests_engine, blockchain_tests_engine_x,
state_tests and transaction_tests -- under a single file name; only
blockchain_tests is this runner's. Install the corpus with
`python3 scripts/bootstrap_mainnet.py`.

Selection options are filters: each only narrows the set of cases that run, and
the selection is always narrowed to the networks this build supports. The run
fails if no case survives. Given no --network, every supported case in the file
runs under the rules its own network label names.

  --network <label>  run only cases at this network; not repeatable
  --name <case>      run only these cases; repeatable
  --notName <case>   skip these cases; repeatable
  --index <n>        run only the case at this index
  --identity-closure <report.json>
                     report original behavior and identities separately; names
                     remain failures. Requires --network, absolute input/report
                     paths, a new report path, and no case/name/index filters.

declared networks:
  {Fork.all.map Fork.toString}
  transitions of the form <fork>To<fork>AtTime<seconds>, for example \
{ForkTransition.toString ⟨.prague, .osaka, .byTimestamp 15000⟩}, or \
<fork>To<fork>At<block>, for example \
{ForkTransition.toString ⟨.berlin, .london, .byBlock 5⟩}

runs at:
  {Fork.supported.map Fork.toString}
  Declared networks this build does not run: {Fork.unimplemented.map Fork.toString}. \
Such a label parses, and every case at it is then refused with \
UnsupportedForkError rather than answered.
"

def main : List String → IO Unit
  | [] => .throw "error : no arguments; run with --help for usage"
  | "--help" :: _ => .println usage
  | "-h" :: _ => .println usage
  -- The banner. A transition-tool framework identifies a binary by running it
  -- with `-v` and matching the first line against the wrapper registered for
  -- it, so this line is a wire surface: keep it one line and keep its shape.
  -- `jaune t8n --info` is the full handshake.
  | "-v" :: _ => .println s!"jaune version {T8n.version}"
  | "--version" :: _ => .println s!"jaune version {T8n.version}"
  | "t8n" :: rest => T8n.run rest
  | "--rules" :: label :: [] => runRulesPrinter label
  | "--rules" :: _ =>
    .throw "error : --rules takes exactly one fork label"
  | "--rules-literal" :: label :: [] => runRulesLiteralPrinter label
  | "--rules-literal" :: _ =>
    .throw "error : --rules-literal takes exactly one fork label"
  | "--mainnet-schedule" :: [] => .println mainnetScheduleJson.pretty
  | "--mainnet-schedule" :: _ =>
    .throw "error : --mainnet-schedule takes no arguments"
  | "--u256" :: pathStr :: [] => do
    if !(← runU256VectorFile pathStr) then IO.Process.exit 1
  | "--jumpdest-control" :: seed :: blobs :: size :: [] => do
    if !(← runJumpdestControl seed blobs size) then IO.Process.exit 1
  | "--jumpdest-control" :: _ =>
    .throw "error : --jumpdest-control takes exactly <seed> <blobs> <size>"
  | "--fake-exp" :: pathStr :: [] => do
    if !(← runFakeExponentialVectorFile pathStr) then IO.Process.exit 1
  | "--vectors" :: addrStr :: pathStr :: opts => do
    .guard (!opts.contains "--identity-closure")
      "error : --identity-closure is only available in fixture mode"
    let addrStr2 := removeHexPrefix addrStr
    let paddedAddrStr :=
      String.ofList (List.replicate (40 - addrStr2.length) '0') ++ addrStr2
    let addr ← (Hex.toAddress? paddedAddrStr).toIO "invalid address"
    let f ← getFork opts
    if !(← runVectorFile f addr pathStr) then
      IO.Process.exit 1
  -- Arity errors for the alternate modes, so that a mode flag given the wrong
  -- number of arguments is reported as itself rather than falling through to
  -- fixture mode and being called an unknown option.
  | "--u256" :: _ => .throw "error : --u256 takes exactly one file path"
  | "--fake-exp" :: _ => .throw "error : --fake-exp takes exactly one file path"
  | "--vectors" :: _ =>
    .throw "error : --vectors takes an address and a file path"
  -- One fixture file, never a directory. Walking a tree here was a second,
  -- unaccounted enumeration path: it produced no per-file classification, no
  -- baseline comparison, no wall-clock guard and no gate lock, so its output
  -- read like a gate result while being none. `check-legacy.sh --dir` is the
  -- enumerator that has all four. `--skip`, which dropped leading *files*,
  -- went with it -- it could not mean anything for a single file.
  | args => do
    let o ← parseFixtureOptions {} args
    match o.paths with
    | [path] => runTestFile o path
    | [] => .throw "error : no fixture file given; run with --help for usage"
    | ps =>
      .throw
        s!"error : expected exactly one fixture file, got {ps.reverse}; a run \
           takes one file, and `check-legacy.sh --dir` is the enumerator for a tree"
