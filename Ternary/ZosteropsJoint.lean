import Ternary.ZosteropsDegree

/-! Payment for quiet sections and heavy incidences on the same grid. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


/-- A live heavy incidence eliminates one of the two potential quiet
sections in the same coordinate. -/
theorem slot_cost (h : Double L) (hj : J.Nodup) {i : Fin d} (hi : i ∈ J) (c : Window d) :
    (4*tickets L J c i)*room J (storm L) c + room J (spot L i) c ≤
      8*room J (storm L) c := by
  rw [room,room,←FiberPair.wt_scale,←FiberPair.wt_add,←FiberPair.wt_scale]
  apply row_le
  intro x
  by_cases he : storm L (stamp J c x) = 1
  · have ha := (slot_loss h hj hi x he).2
    simp only [spot,he,Nat.mul_one]; omega
  have hz : storm L (stamp J c x) = 0 := by unfold storm at he ⊢; split <;> grind
  simp [spot,hz]

theorem tickets_cap (hj : J.Nodup) (ht : 0 < room J (storm L) c) :
    total J (tickets L J c) ≤ 2*J.length := by
  have he : total J (tickets L J c) ≤ total J (fun _ => 2) := by
    apply total_le
    intro i hi
    exact quiet_two (by rwa [mass_sum hj hi])
  rw [total_const] at he
  grind

theorem joint_cap (h : Double L) (hj : J.Nodup) (c : Window d) :
    (4*room J (storm L) c)*total J (tickets L J c) + room J (spent L J) c ≤
      (8*J.length)*room J (storm L) c := by
  have hp (i : Fin d) (hi : i ∈ J) :
      (4*room J (storm L) c)*tickets L J c i + room J (spot L i) c ≤
        8*room J (storm L) c := by
    have := slot_cost h hj hi c
    grind
  have ht := total_le _ _ _ hp
  rw [total_plus,total_scale,←spent_render,total_const] at ht
  grind

end Ternary.Zosterops
