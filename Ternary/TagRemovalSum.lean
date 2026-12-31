import Ternary.SuncrestColumns

/-! The two letters other than a missing tag split the entire cost. -/
namespace Ternary.TagRemoval
open Cycle Lift
set_option maxHeartbeats 7630000
set_option maxRecDepth 7636

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)

theorem two (a : Hue) (s : Side) (p : tag s≠a) :
    s.hit (alt a false)+s.hit (alt a true)=1 := by
  cases s <;> rename_i v <;> revert a v <;> decide

theorem card {α : Type} (L : List α) :
    Lower.total L (fun _ => 1)=L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [Lower.total_cons,ih,List.length_cons,Nat.add_comm]

theorem read (L : List (Box (d+1))) (i : Fin (d+1)) (x : Hue) :
    (restrictList L i x).length=Lower.total L (fun b => (coord b i).hit x) := by
  rw [←card,Chart.restrict_total]
  simp only [Nat.mul_one,Suncrest.access]

theorem exact_sum {L : List (Box (d+1))} {i : Fin (d+1)} {a : Hue}
    (p : ∀ b∈L, word b i≠a) :
    (restrictList L i (alt a false)).length+
      (restrictList L i (alt a true)).length=L.length := by
  rw [read,read]
  induction L with
  | nil => rfl
  | cons b L ih =>
    have t := ih (fun c u => p c (List.mem_cons_of_mem _ u))
    have s := two a (coord b i) (p b (by simp))
    rw [Lower.total_cons,Lower.total_cons,List.length_cons]
    omega

end Ternary.TagRemoval
