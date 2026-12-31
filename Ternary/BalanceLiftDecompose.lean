import Ternary.BalanceEdgesDifference

/-! A vanishing complementary bill decomposes every count into axis charges. -/
namespace Ternary.BalanceLift
open Cycle Lift
set_option maxHeartbeats 8210000
set_option maxRecDepth 8216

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
open BalanceEdges (term coeff above high high_same)
theorem expand {D : Bits d} {f : Bits d → Nat} (p : Flat D f)
    (z : ∀ y, f (upper D y)=0) (x : Bits d) :
    f x=tallyD (term D f x) := by
  let F := fun y => (f y : Int)-tallyD (term D f y)
  have b : F x=F (upper D x) := by
    apply bridge F (fun i => D i=true)
    · intro i e y a b
      have g := BalanceEdges.diff p z y e
      have t := BalanceEdges.step D f y e
      cases a <;> cases b <;> unfold F <;> omega
    intro i n
    rw [above,ite_eq_right n]
  have m : term D f (upper D x)=fun _ => 0 := by
    funext i
    by_cases n : D i=true
    · simp [term,high _ _ n]
    simp [term,n]
  unfold F at b
  rw [m,z,BalanceParity.zero] at b
  omega

def Exhausted (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d) :=
  ∀ s y, g s (upper (Mark E e r (W s)) y)=0

theorem empty {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (v : Outside W E) (m : Valid E e r)
    (p : Affine W g E e r) (n : bill g≤2^d) : Exhausted W g E e r := by
  have b := BalanceSupport.inequality c v m p
  intro s x
  have k := Juniperjay.at_point (reserve W g E e r s) x
  change reserve W g E e r s x=0
  have q : area (reserve W g E e r s)≤bill (reserve W g E e r) := by
    rcases six_cases s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bill,sum6] <;> omega
  omega

end Ternary.BalanceLift
