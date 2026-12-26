import Ternary.ZosteropsSlots

/-! A bound from the number of heavy neighbours in distinct directions. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


def spot (L : List (Box d)) (i : Fin d) (v : Window d) :=
  (4*storm L v)*live L v i

theorem spent_sum (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    spent L J v = total J (fun i => spot L i v) := by
  simp only [spent,useAt,spot,total_scale]
  grind

theorem spent_render (J : List (Fin d)) (L : List (Box d)) (c : Window d) :
    room J (spent L J) c = total J (fun i => room J (spot L i) c) := by
  simp only [room,spent_sum]
  exact row_total _ _ (fun x i => spot L i (stamp J c x))

theorem spent_restore {i : Fin d} (hi : i∈J) (L : List (Box d)) (c : Window d) :
    room J (spent L J) c =
      room J (spot L i) c + room J (spent L (J.erase i)) c := by
  have he (v : Window d) : spent L J v = spot L i v + spent L (J.erase i) v := by
    rw [spent_sum,FiberPair.total_perm (List.perm_cons_erase hi),total_cons,spent_sum]
  simp only [room,he,FiberPair.wt_add]

theorem spent_cap (L : List (Box d)) (J : List (Fin d)) (c : Window d) :
    room J (spent L J) c ≤ (4*J.length)*room J (storm L) c := by
  rw [room,room,←FiberPair.wt_scale]
  apply row_le
  intro x
  unfold spent
  exact Nat.mul_le_mul_right _ (by have := ceiling L J (stamp J c x); omega)

/-- Each additional live direction through a heavy point requires
a different heavy point, even in the induced subgrid. -/
theorem heavy_degree (h : Double L) (hj : J.Nodup)
    (x : Row) (ht : storm L (stamp J c x) = 1) :
    1 + total J (live L (stamp J c x)) ≤ room J (storm L) c := by
  induction J generalizing c with
  | nil =>
    simpa [room,names,FiberPair.weight,FiberPair.censusOn,stamp] using
      (show 1 ≤ storm L c from Nat.le_of_eq ht.symm)
  | cons i J ih =>
    have hi : i∈i::J := List.mem_cons_self
    have ha := slot_loss h hj hi x ht
    have he := through hj hi c x
    rw [List.erase_cons_head] at he
    have hb := ih (c:=child c i (x i.val)) (List.nodup_cons.mp hj).2 (by rwa [he])
    rw [he] at hb
    simp only [mass,List.erase_cons_head,total_cons] at ha ⊢
    omega

theorem degree_cap (h : Double L) (hj : J.Nodup) (c : Window d) :
    room J (spent L J) c + 4*room J (storm L) c ≤
      (4*room J (storm L) c)*room J (storm L) c := by
  let t := room J (storm L) c
  change _ + _ ≤ (4*t)*_
  rw [room,room,←FiberPair.wt_scale,←FiberPair.wt_add,←FiberPair.wt_scale]
  apply row_le
  intro x
  by_cases he : storm L (stamp J c x) = 1
  · have ha : 1 + total J (live L (stamp J c x)) ≤ t := heavy_degree h hj x he
    simp only [spent,useAt,he,Nat.mul_one]; omega
  have hz : storm L (stamp J c x) = 0 := by unfold storm at he ⊢; split <;> grind
  simp [spent,hz]

end Ternary.Zosterops
