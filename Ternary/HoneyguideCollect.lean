import Ternary.HoneyguideRise

/-! Total incoming capacity with class-size multiplicity. -/
namespace Ternary.Honeyguide
open Lower Chart
set_option maxHeartbeats 4650000
set_option maxRecDepth 4656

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
theorem collect_one (L : List (Box d)) (f : Box d → Nat) :
    total L (fun b => total L (fun a => memberOf b a*f a))=
    total L (fun a => Pochard.size L a*f a) := by
  rw [switchSums L L (fun b a => memberOf b a*f a)]
  apply Sittella.sum_eq
  intro a _
  have g (b) : memberOf b a*f a=f a*memberOf a b := by rw [flip b a,Nat.mul_comm]
  rw [funext g,total_scale,Nat.mul_comm]
  rfl

theorem column_sum (h : CometCore.Twice L) (v : c∈L) :
    total L (fun b => Pochard.size L b*upward b c)≤2^d*total L (fun b => rise b c) := by
  rw [←collect_one L (fun a => upward a c),←total_scale]
  exact total_le L _ _ (fun b _ => joint h v b)

theorem volume (h : CometCore.Twice L) :
    total L (fun b => total L (fun c => Pochard.size L b*upward b c))≤
      2^d*total L (fun b => total L (rise b)) := by
  rw [switchSums L L (fun b c => Pochard.size L b*upward b c),
    switchSums L L rise,←total_scale]
  exact total_le L _ _ (fun _ v => column_sum h v)

end Ternary.Honeyguide
