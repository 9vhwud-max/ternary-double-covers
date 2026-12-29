import Ternary.NeedletailSupport

/-! A connected ordinary graph at mean degree 360 over 71, with any mask count. -/
namespace Ternary.Needletail
open Lower Chart
set_option maxHeartbeats 4670000
set_option maxRecDepth 4676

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
open Millbird
theorem connected (h : CometCore.Twice L) (g : JoinedGraph L)
    (s : 71*CometInd.edges L≤180*L.length) :
    CometCore.weight L≤2^d*L.length := by
  by_cases u : AllOpen L
  · exact open_degree h u s
  exact Booby.eight h (fun b i c j _ => one_key g u b i c j) (by omega)

theorem mixed (h : DawnMix.Mixed A M) (g : JoinedGraph A)
    (s : 71*CometInd.edges A≤180*A.length) : 2^d≤A.length+M.length := by
  have v := connected (Pipipi.ordinary h) g s
  have t := Pipipi.account h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem full (h : Double L) (g : JoinedGraph L)
    (s : 71*CometInd.edges L≤180*L.length) : 2^d≤L.length := by
  have v : DawnMix.Mixed L [] := by intro p;simp [tally] at *;exact h p
  simpa using mixed v g s

end Ternary.Needletail
