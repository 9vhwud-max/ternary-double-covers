import Ternary.HoneyguideCollect

/-! Both directed edge fees can be spent on the unique ascending direction. -/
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
theorem one_credit (b c : Box d) : rise b c+rise c b≤remote b c := by
  by_cases v : Rise b c
  · have t : ¬Rise c b := fun u => u.2.2 (one_way v)
    simp [rise,v,t,remote,v.1,adj,v.2.1]
  by_cases u : Rise c b
  · rw [remote,ite_eq_right (Ne.symm u.1),reverse_adj]
    simp [rise,v,u,adj,u.2.1]
  simp [rise,u,v]

theorem credits (L : List (Box d)) :
    2*total L (fun b => total L (rise b)) ≤ total L (fun b => total L (remote b)) := by
  have g : total L (fun b => total L (rise b))+total L (fun b => total L (fun c => rise c b)) ≤
      total L (fun b => total L (remote b)) := by
    rw [←total_plus]
    apply total_le
    intro b _
    rw [←total_plus]
    exact total_le L _ _ (fun c _ => one_credit b c)
  rw [←switchSums L L rise] at g
  omega

theorem discount (h : CometCore.Twice L) :
    2*total L (fun b => total L (fun c => Pochard.size L b*upward b c)) ≤
      2^d*total L (fun b => total L (remote b)) := by
  have v := Nat.mul_le_mul_left (2^d) (credits L)
  rw [Nat.mul_left_comm] at v
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (volume h)) v

end Ternary.Honeyguide
