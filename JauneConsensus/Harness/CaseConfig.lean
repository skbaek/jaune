import JauneConsensus.Harness.ConfigOverride
import JauneConsensus.Harness.Discovery

/-!
# The configuration a case runs under (conformance harness)

A vector case may carry a `config.yaml` (`tests/formats/README.md`, "Config"): the configuration
the case was generated with. From `v1.7.0` every runner whose cases are generated under a
matching configuration ships one (`epoch_processing`, `rewards`, `sync`, `fast_confirmation`,
`merkle_proof`, `light_client`, `fork_choice_compliance`, ...). Every handler reads the case's
configuration through `caseConfig`: the base `Config` of the case's preset with the file applied
by the generated setters (`Config.applyOverrides`, `Harness/ConfigOverride.lean`). The reading is
strict: a key that is not a configuration variable, a value of the wrong form or width, or a
`PRESET_BASE` other than the case's is refused, and the case fails at its `config.yaml`.
-/

namespace JauneConsensus.Harness

open Yaml JauneConsensus

/-- The configuration a case runs under: the base `Config` of its preset, with the case's
`config.yaml` applied when it has one (`Config.applyOverrides`). -/
def caseConfig (c : Case) : IO (Except ConfigError Config) := do
  let some base := Config.ofPreset? c.preset
    | return .error (.presetBase c.preset "minimal or mainnet")
  if !c.has "config.yaml" then return .ok base
  let doc := parse (← IO.FS.readBinFile (c.directory / "config.yaml"))
  pure ((doc.mapError ConfigError.yaml).bind (base.applyOverrides ·))

/-- The case's files other than its `config.yaml`, for a handler that has read its configuration
through `caseConfig` and checks the rest of its files exactly. -/
def Case.filesBesideConfig (c : Case) : List String := c.files.erase "config.yaml"

end JauneConsensus.Harness
