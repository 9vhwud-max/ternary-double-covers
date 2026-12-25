import Ternary.PineTest

/-! A certificate on the three-cube that prices incomplete corners by the degree at their base. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Check
open Cube.Gram (Feature directTerm crossTerm)

def rows : List Feature :=
  [⟨1, [0,0,1,-2,-1,2,0,0], 43⟩,
   ⟨1, [0,0,2,-3,-2,3,0,0], 7⟩,
   ⟨1, [2,-3,0,1,0,1,-3,3], 4⟩,
   ⟨0, [0,0,4,-1,-4,1,0,0], 18⟩,
   ⟨0, [0,3,2,-1,2,-1,4,-1], 21⟩,
   ⟨1, [3,-3,0,1,0,1,-2,-1], 1⟩,
   ⟨1, [3,-4,0,1,0,1,-3,4], 6⟩,
   ⟨0, [0,3,3,-1,3,-1,4,-1], 6⟩,
   ⟨0, [0,4,2,-1,2,-1,4,-1], 17⟩,
   ⟨1, [4,-4,0,1,0,1,-3,1], 16⟩,
   ⟨1, [0,1,0,0,0,0,1,-4], 16⟩]

def shut (x y a c : Nat) := (1-x)*(1-y)*a*c

def shine (x y z a b c d e f : Nat) :=
  z * shut x y a c + y * shut x z b e + x * shut y z d f

def outlay (x y z a b c d e f : Nat) :=
  (1500*(x*y+x*z+y*z) + 141*Cube.PineTest.blank x y z a b c d e f) +
    (directTerm x y z a b c e rows + directTerm y x z c d a f rows + directTerm z x y e f b d rows)

def income (x y z a b c d e f : Nat) :=
  (892*(x+y+z) + 1021*(x*y*a*c + x*z*b*e + y*z*d*f) + 1400*shine x y z a b c d e f) +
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

set_option maxHeartbeats 60000000 in
theorem vertices : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
    check i0.val i2.val i4.val i6.val j0.val j1.val j4.val j5.val k0.val k1.val k2.val k3.val := by
  decide +kernel

end Check

end Ternary.Shrike
