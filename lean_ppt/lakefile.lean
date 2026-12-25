import Lake
open Lake DSL

package ppt_lean where
  -- add options here if needed

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.9.1"

@[default_target]
lean_lib Ppt

lean_exe ppt_tex where
  root := `Main
