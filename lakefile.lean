import Lake
open Lake DSL

package cndsemantics

@[default_target]
lean_lib Main

@[default_target]
lean_lib Coverage

@[default_target]
lean_lib Spatial

@[default_target]
lean_lib Counterfactuals

@[default_target]
lean_lib QuickXplain

@[default_target]
lean_lib GroupBounds

@[default_target]
lean_lib CyclicRotation

@[default_target]
lean_lib GlobalCounterfactuals

@[default_target]
lean_lib TwoOutsiders

-- Open proof obligation (contains `sorry`). Not a default target:
-- build explicitly with `lake build CyclicConjecture`.
lean_lib CyclicConjecture

require mathlib from
  git "https://github.com/leanprover-community/mathlib4" @ "master"

require batteries from
  git "https://github.com/leanprover-community/batteries" @ "main"
