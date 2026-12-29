import Ternary.SunangelCenter

/-! Every new hit outside the centre requires a lost pair position. -/
namespace Ternary.Wryneck
open Lower Chart
set_option maxHeartbeats 4700000
set_option maxRecDepth 4706

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
/-- A neighbour lost at least one pair position of the centre. -/
noncomputable def lower (b c : Box d) :=
  if live b c ∧ StepOut b c then 1 else 0

noncomputable def drops (L : List (Box d)) (b : Box d) := total L (lower b)

theorem one (p : Point d) (v : live b c) :
    hit (hull b c) p≤hit c p+lower b c := by
  by_cases z : StepOut b c
  · have := CometCore.hitBit (hull b c) p
    rw [lower,ite_eq_left ⟨v,z⟩]
    omega
  rw [(shape v).2.2.2 z]
  by_cases w : hit (project b c) p=0
  · omega
  have y := (projection v z).2.1 p w
  have := CometCore.hitBit (project b c) p
  omega

theorem point_bound (b : Box d) (L : List (Box d)) (p : Point d) :
    tally (graft b L) p≤tally L p+drops L b := by
  unfold drops
  induction L with
  | nil => exact Nat.le_refl _
  | cons c L ih =>
    rw [graft,total_cons]
    change tally _ p≤hit c p+tally L p+_
    split
    · next v =>
      change hit (hull b c) p+tally (graft b L) p≤_
      have := one p v
      omega
    omega

theorem bound (h : CometCore.Twice L) (b : Box d) (p : Point d) :
    tally (graft b L) p≤2+2*(drops L b/2) := by
  have := point_bound b L p
  have := Sandgrouse.ceiling h p
  have := Sunangel.even h b p
  omega

theorem local_double (h : CometCore.Twice L) (s : drops L b≤1) :
    CometCore.Twice (graft b L) := by
  intro p
  have := bound h b p
  have := Sunangel.even h b p
  omega

end Ternary.Wryneck
