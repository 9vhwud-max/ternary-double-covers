import Ternary.TagAffineFlat

/-! Keep the simultaneous lower floor in every reflected fibre. -/
namespace Ternary.TagPolarity
open Cycle Lift
set_option maxHeartbeats 7940000
set_option maxRecDepth 7946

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
open TagFormula (costs)
open Fernjay (erase mirror)
theorem floor_mirror (E a : Bits d) (f : Bits d → Nat)
    (z : Flat E f) (r : Nat) (b : ∀ x, r≤f x) :
    area (fun x => f (erase E (shift a x)))+r*2^d≤2*area f := by
  rw [translate a (fun x => f (erase E x))]
  have m := congrArg (area (n:=d)) (funext (mirror E f z))
  rw [Marshjay.add,Marshjay.add,translate] at m
  have l := weight (fun x => f (shift E (erase E x))) r (fun _ => b _)
  omega

theorem budget (e w : Colors d) (f : Bits d → Nat)
    (z : Flat (special e w) f) (r : Nat) (b : ∀ x, r≤f x) :
    area (fun x => f (observe w (sample e x)))+r*2^d≤2*area f := by
  simp only [Reedjay.read_sample]
  exact floor_mirror _ _ _ z r b

end Ternary.TagPolarity
