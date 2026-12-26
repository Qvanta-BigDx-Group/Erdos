import Lake

open Lake DSL

package Qvanta where
  version := v!"0.1.0"
  fixedToolchain := true
  -- Mathlib uses the module system; these files deliberately do not.
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib Qvanta

lean_lib ComparatorChallenges where globs := #[`ComparatorChallenges.+]
