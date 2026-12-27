import Ternary.MotmotBill

/-! Transpose the charges and bound input costs by the projected rank. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem column_bound (g : Minimal L U) (m : Solo L i)
    {T : List (Fin (d+1))} (n : T.Nodup) :
    total T (fun j => bill L U j i) ≤ capacity L i := by
  let V := T.filter (fun j => decide (Exit L U j i))
  have z : V.Nodup := List.Pairwise.filter _ n
  have e (a) (ha : a∈V) : Sends L a i :=
    g.signal (of_decide_eq_true (List.mem_filter.mp ha).2)
  have b := incoming_bound g.even m z e
  have t : total V (fun j => fee L j i)≤total V (fun _ => singlesAt L i/3) := by
    apply total_le
    intro j _
    have := fee_bound L j i
    omega
  rw [total_const] at t
  unfold bill capacity
  rw [weighted]
  refine Nat.le_trans t ?_
  rw [Nat.mul_comm (singlesAt L i/3)]
  exact Nat.mul_le_mul_right _ (by omega)

def Axes (A : List (Box d)) (T : List (Fin d)) :=
  T.Nodup ∧ ∀ i, i∈T ↔ Solo A i

theorem axes (A : List (Box d)) : ∃ T, Axes A T :=
  ⟨(List.finRange d).filter (fun i => decide (Solo A i)),
    List.Pairwise.filter _ (List.nodup_finRange d),fun _ => by simp⟩

theorem global (g : Minimal L U) {T : List (Fin (d+1))} (a : Axes L T) :
    total T (demand L U) ≤ total T (capacity L) := by
  have e : total T (demand L U) ≤ total T (fun i => total T (bill L U i)) := by
    apply total_le
    intro i hi
    exact row_bound g ((a.2 _).mp hi) T (fun j => (a.2 j).mpr)
  rw [transpose] at e
  refine Nat.le_trans e ?_
  apply total_le
  intro i hi
  exact column_bound g ((a.2 _).mp hi) a.1

end Ternary.Motmot
