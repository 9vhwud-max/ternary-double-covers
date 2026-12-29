import Ternary.SunangelGraft

/-! The original point multiplicities inside the test box are unchanged. -/
namespace Ternary.Sunangel
open Lower Chart
set_option maxHeartbeats 4690000
set_option maxRecDepth 4696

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
theorem unchanged (L : List (Box d)) {p : Point d} (x : hit b p≠0) :
    tally (graft b L) p=tally L p := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [graft]
    change tally _ p=hit c p+tally L p
    split
    · next v =>
      have y := cell v p
      unfold inter at y
      rw [(CometCore.hitBit b p).resolve_left x,Nat.one_mul,Nat.one_mul] at y
      change hit (hull b c) p+tally (graft b L) p=_
      rw [ih,y]
    next v =>
      have g : hit c p=0 := Classical.byContradiction fun t => v ⟨p,Nat.mul_ne_zero x t⟩
      rw [g,Nat.zero_add,ih]

theorem center (h : CometCore.Twice L) (u : b∈L) {p : Point d} (x : hit b p≠0) :
    tally (graft b L) p=2 := by
  rw [unchanged L x]
  have w : hit b p≤tally L p := member (fun c => hit c p) u
  exact (h p).resolve_left (by omega)

end Ternary.Sunangel
