import Ternary.BeecreeperSix

/-! A stronger linear closed-class rebate starting at size six. -/
namespace Ternary.Beecreeper
open Lower Chart
set_option maxHeartbeats 4630000
set_option maxRecDepth 4636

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
theorem class_six (h : DawnMix.Mixed L M) (z : Reduced L M)
    (u : b∈L) (y : ¬OpenClass L b) : 6≤Pochard.size L b := by
  obtain ⟨A,C,s,v,e⟩ := Barnowl.extract u y
  rw [←e]
  exact six h z s (List.length_pos_of_mem v)

theorem gain (r : Nat) (w : 5≤r) :
    89+53*(r-5)≤Pinefinch.saving r := by
  unfold Pinefinch.saving Pinefinch.quote Pinefinch.tri
  repeat' first | omega | split

theorem credit (h : DawnMix.Mixed L M) (z : Reduced L M) :
    89*closed (fun _ => 1) L+53*closed (fun r => r-5) L≤
      closed Pinefinch.saving L := by
  unfold closed
  rw [←total_scale,←total_scale,←total_plus]
  apply total_le
  intro b u
  unfold closedAt
  split
  · simp
  next y =>
    have v := class_six h z u y
    simp only [Nat.mul_one]
    exact gain _ (by omega)

theorem deficit (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.length+M.length+k≤2^d) :
    430*L.length+756*k+89*closed (fun _ => 1) L+53*closed (fun r => r-5) L≤
      170*CometInd.edges L := by
  have a := Pipipi.shortage h t
  rw [(three_iff L).mpr (none_three h z)] at a
  have := credit h z
  omega

end Ternary.Beecreeper
