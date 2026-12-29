import Ternary.RoughlegModel

/-! Actual letter slices preserve the model and the twofold incidence identity. -/
namespace Ternary.Roughleg
open Lower Chart
set_option maxHeartbeats 4720000
set_option maxRecDepth 4726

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
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}
theorem extension_hit (x : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit x (extendAt p i v) = (axis x i).hit v * hit (shrink x i) p := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
        (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
      rw [ih,Nat.mul_left_comm]

theorem restrict_tally (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (p : Point d) :
    tally (restrictList L i v) p=tally L (extendAt p i v) := by
  change total (restrictList L i v) (fun a => hit a p)=_
  rw [restrict_total]
  simp only [←extension_hit]
  rfl

theorem Model.slice {A B : List (Box (d+1))} (h : Model A B) (i : Fin (d+1)) (v : Fin 3) :
    Model (restrictList A i v) (restrictList B i v) := by
  refine ⟨shrink_pure v i h.first,shrink_pure v i h.last,?_,?_⟩
  · intro p
    rw [restrict_tally]
    exact h.good _
  intro p
  rw [restrict_tally,restrict_tally]
  exact h.even _

def part (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :=
  (restrictList L i v).length

theorem length_total (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    part L i v=total L (fun b => (axis b i).hit v) := by
  have t := restrict_total L i v (fun _ => 1)
  simp only [total_const,Nat.one_mul,Nat.mul_one] at t
  exact t

theorem part_le (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    part L i v≤L.length := by
  unfold part restrictList
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem triple {L : List (Box (d+1))} (u : Elm.Pure L) (i : Fin (d+1)) :
    part L i 0+part L i 1+part L i 2=2*L.length := by
  rw [length_total,length_total,length_total,←total_plus,←total_plus,←total_const]
  apply Sittella.sum_eq
  intro a w
  rw [side_mass,in_pairs (u a w)]

end Ternary.Roughleg
