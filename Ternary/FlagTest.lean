import Ternary.Moments

/-! Three-dimensional flag inequality. For a distinguished axis i
the two flags compare the incident bit in another direction j with
its translate along i. The weight is 4 when both opposite i edges
are absent and 3 when both are present. Split signed products into
their positive and negative parts to stay in the naturals. -/
namespace Ternary.Chart.Cube.Flag

def term (x y z a b c d : Nat) :=
  x * (4*(1-c)*(1-d) + 3*c*d) * (y*z+a*b)

def outlay (x y z a b c d e f : Nat) :=
  30*(x*y+x*z+y*z) +
    (term x y z a b c e + term y x z c d a f + term z x y e f b d)

def income (x y z a b c d e f : Nat) :=
  19*(x+y+z) + 20*(x*y*a*c + x*z*b*e + y*z*d*f) +
    (term x y b a z c e + term y x d c z a f + term z x f e y b d)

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

set_option maxHeartbeats 12000000 in
theorem vertices : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
    check i0.val i2.val i4.val i6.val j0.val j1.val j4.val j5.val k0.val k1.val k2.val k3.val := by
  decide +kernel

end Ternary.Chart.Cube.Flag
