import Lean

/-! Fixture for `scripts/CheckKernel.lean`, which must reject it; built by
`scripts/check-kernel-fixture.sh`, not by `lake build`.

A theorem of `False` added with `debug.skipKernelTC`, so the kernel never checked it. Its value is a
proof of `True`. -/

open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <|
  .thmDecl ⟨⟨`unchecked, [], mkConst ``False⟩, mkConst ``True.intro, []⟩
