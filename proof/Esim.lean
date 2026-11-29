/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import Esim.Basic
import Esim.Sound

/-!
# ESIM

The checker for certificates of unsatisfiability by exhaustive simulation of
a circuit with few inputs (`Esim/Basic.lean`) and its soundness theorem
(`Esim/Sound.lean`).  The build prints the axioms the theorem rests on.
-/

#print axioms Esim.check_sound
