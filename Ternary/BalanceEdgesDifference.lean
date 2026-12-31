import Ternary.BalanceEdgesUpper

/-! A zero upper vertex turns each selected difference into an unsigned charge. -/
namespace Ternary.BalanceEdges
open Cycle Lift
set_option maxHeartbeats 8200000
set_option maxRecDepth 8206

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
theorem diff {D : Bits d} {f : Bits d → Nat} (p : Flat D f)
    (z : ∀ y, f (upper D y)=0) (x : Bits d) {i : Fin d} (e : D i=true) :
    f (put x i false)=f (put x i true)+coeff D f x i := by
  have k (j : Fin d) (r : D j≠true) : x j=upper D x j := by
    rw [above,ite_eq_right r]
  have v := Fernjay.independent D f p e k
  have w : put (upper D x) i true=upper D x := by
    exact (congrArg (put (upper D x) i) (high D x e).symm).trans (same _ _)
  unfold slope at v
  rw [w,z] at v
  unfold coeff
  omega

theorem step (D : Bits d) (f : Bits d → Nat) (x : Bits d) {i : Fin d} (e : D i=true) :
    tallyD (term D f (put x i false))=
      tallyD (term D f (put x i true))+coeff D f x i := by
  have h (j : Fin d) (m : j≠i) :
      term D f (put x i false) j=term D f (put x i true) j := by
    simp only [term,coeff,other _ _ m,high_same _ _ e]
  have q := BalanceParity.except_at _ _ i h
  simpa [term,coeff,self,e,high_same _ _ e] using q

end Ternary.BalanceEdges
