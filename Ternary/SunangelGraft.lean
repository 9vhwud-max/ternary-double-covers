import Ternary.SunangelRecover

/-! One even list in a single key over every test box. -/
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
/-- Complete precisely the nonempty intersections. Include the loop if present. -/
noncomputable def graft (b : Box d) : List (Box d) → List (Box d)
  | [] => []
  | c::A => if live b c then hull b c::graft b A else graft b A

theorem length (b : Box d) (L : List (Box d)) :
    (graft b L).length=total L (adj b) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases v : live b c <;> simp [graft,v,ih,adj,Nat.add_comm]

theorem same_key (w : a∈graft b L) : key a=key b := by
  induction L with
  | nil => simp [graft] at w
  | cons c L ih =>
    rw [graft] at w
    split at w
    · next v =>
      rcases List.mem_cons.mp w with rfl|e
      · exact (shape v).1
      exact ih e
    exact ih w

theorem total_at (b : Box d) (L : List (Box d)) (p : Point d) :
    tally (graft b L) p=total L (lit (test b p) b) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [graft,total_cons]
    split
    · next v =>
      change hit (hull b c) p+tally (graft b L) p=_
      rw [ih,recover v]
    next v => rw [vanished v,Nat.zero_add,ih]

theorem even (h : CometCore.Twice L) (b : Box d) (p : Point d) :
    tally (graft b L) p%2=0 := by
  rw [total_at]
  exact Sandgrouse.row_even h b _

end Ternary.Sunangel
