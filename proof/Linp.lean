/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import Linp.Basic
import Linp.Sound

/-!
# LINP

The checker for certificates of unsatisfiability by an inconsistent linear
system modulo `p` (`Linp/Basic.lean`) and its soundness theorem
(`Linp/Sound.lean`).  The build prints the axioms the theorem rests on.
-/

#print axioms Linp.check_sound
