import Ternary.GramTest

/-! Fourteen flag squares with a reverse charge for unmarked corners. -/
namespace Ternary.Chart.Cube.PineTest
open Gram (Feature directTerm crossTerm)

def rows : List Feature :=
  [⟨1, [0,0,0,1,0,-1,0,0], 5⟩,
   ⟨1, [0,0,3,2,-3,-2,0,0], 1⟩,
   ⟨1, [0,0,2,-1,-2,1,0,0], 1⟩,
   ⟨1, [0,0,1,-1,-1,1,0,0], 12⟩,
   ⟨0, [0,1,1,1,1,1,0,-1], 10⟩,
   ⟨1, [3,0,0,1,0,1,-3,3], 4⟩,
   ⟨1, [1,0,0,1,0,1,-1,-3], 1⟩,
   ⟨0, [0,1,-3,-1,-3,-1,0,1], 2⟩,
   ⟨1, [1,0,-1,2,-1,2,-3,-2], 1⟩,
   ⟨1, [0,0,0,1,0,1,-1,-2], 2⟩,
   ⟨1, [0,0,0,1,0,1,-2,1], 1⟩,
   ⟨0, [0,0,0,3,0,3,0,-2], 1⟩,
   ⟨0, [0,0,1,-1,-1,1,0,0], 6⟩,
   ⟨0, [0,0,3,1,-3,-1,0,0], 6⟩]

def blank (x y z a b c d e f : Nat) :=
  if x+y+z = 0 then a*c+b*e+d*f else 0

def outlay (x y z a b c d e f : Nat) :=
  (290*(x*y+x*z+y*z) + 18*blank x y z a b c d e f) +
    (directTerm x y z a b c e rows + directTerm y x z c d a f rows + directTerm z x y e f b d rows)

def income (x y z a b c d e f : Nat) :=
  180*(x+y+z) + 168*(x*y*a*c + x*z*b*e + y*z*d*f) +
    (crossTerm x y z a b c e rows + crossTerm y x z c d a f rows + crossTerm z x y e f b d rows)

def check (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) : Prop :=
    outlay i0 j0 k0 j1 k1 i2 k2 i4 j4 +
    outlay i0 j1 k1 j0 k0 i2 k3 i4 j5 +
    outlay i2 j0 k2 j1 k3 i0 k0 i6 j4 +
    outlay i2 j1 k3 j0 k2 i0 k1 i6 j5 +
    outlay i4 j4 k0 j5 k1 i6 k2 i0 j0 +
    outlay i4 j5 k1 j4 k0 i6 k3 i0 j1 +
    outlay i6 j4 k2 j5 k3 i4 k0 i2 j0 +
    outlay i6 j5 k3 j4 k2 i4 k1 i2 j1 ≤
    income i0 j0 k0 j1 k1 i2 k2 i4 j4 +
    income i0 j1 k1 j0 k0 i2 k3 i4 j5 +
    income i2 j0 k2 j1 k3 i0 k0 i6 j4 +
    income i2 j1 k3 j0 k2 i0 k1 i6 j5 +
    income i4 j4 k0 j5 k1 i6 k2 i0 j0 +
    income i4 j5 k1 j4 k0 i6 k3 i0 j1 +
    income i6 j4 k2 j5 k3 i4 k0 i2 j0 +
    income i6 j5 k3 j4 k2 i4 k1 i2 j1

instance (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) :
    Decidable (check i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3) := by
  unfold check
  infer_instance

set_option maxHeartbeats 35000000 in
theorem vertices : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
    check i0.val i2.val i4.val i6.val j0.val j1.val j4.val j5.val k0.val k1.val k2.val k3.val := by
  decide +kernel

end Ternary.Chart.Cube.PineTest
