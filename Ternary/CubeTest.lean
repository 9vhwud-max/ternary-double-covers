import Ternary.Shop

/-! A local inequality for an arbitrary set of edges of a Boolean cube.
There are twelve independent edge indicators. The 4096 checks are
reduced by the Lean kernel, not by an external decision procedure. -/
namespace Ternary.Chart.Cube
def loss (x y z : Nat) :=
  6*(x*y+x*z+y*z) + x*(1-y)*(1-z) + y*(1-x)*(1-z) + z*(1-x)*(1-y)

def gain (x y z u v w : Nat) := 4*(x+y+z) + 3*(u+v+w)

def localTest (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) : Prop :=
    loss i0 j0 k0 +
    loss i0 j1 k1 +
    loss i2 j0 k2 +
    loss i2 j1 k3 +
    loss i4 j4 k0 +
    loss i4 j5 k1 +
    loss i6 j4 k2 +
    loss i6 j5 k3 ≤
    gain i0 j0 k0 (i0*j0*j1*i2) (i0*k0*k1*i4) (j0*k0*k2*j4) +
    gain i0 j1 k1 (i0*j1*j0*i2) (i0*k1*k0*i4) (j1*k1*k3*j5) +
    gain i2 j0 k2 (i2*j0*j1*i0) (i2*k2*k3*i6) (j0*k2*k0*j4) +
    gain i2 j1 k3 (i2*j1*j0*i0) (i2*k3*k2*i6) (j1*k3*k1*j5) +
    gain i4 j4 k0 (i4*j4*j5*i6) (i4*k0*k1*i0) (j4*k0*k2*j0) +
    gain i4 j5 k1 (i4*j5*j4*i6) (i4*k1*k0*i0) (j5*k1*k3*j1) +
    gain i6 j4 k2 (i6*j4*j5*i4) (i6*k2*k3*i2) (j4*k2*k0*j0) +
    gain i6 j5 k3 (i6*j5*j4*i4) (i6*k3*k2*i2) (j5*k3*k1*j1)

instance (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) : Decidable (localTest i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3) := by
  unfold localTest
  infer_instance

set_option maxHeartbeats 7000000 in
theorem vertices : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
    localTest i0.val i2.val i4.val i6.val j0.val j1.val j4.val j5.val k0.val k1.val k2.val k3.val := by decide +kernel
end Ternary.Chart.Cube
