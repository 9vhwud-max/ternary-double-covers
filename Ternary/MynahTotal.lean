import Ternary.MynahPurse

/-! Charge actual lost tests against the new ceiling. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem incoming_cost (g : Minimal L U) (m : Solo L i)
    {T : List (Fin (d+1))} (n : T.Nodup) :
    total T (fun j => bill L U j i) ≤ purse (singlesAt L i) := by
  by_cases t : singlesAt L i=6
  · let V := T.filter (fun j => decide (Exit L U j i))
    have z : V.Nodup := List.Pairwise.filter _ n
    have e (a) (ha : a∈V) : Sends L a i :=
      g.signal (of_decide_eq_true (List.mem_filter.mp ha).2)
    have h := receipts g.even (Nat.le_of_eq t) m z e
    unfold Motmot.bill purse
    rw [Motmot.weighted,ite_eq_left t]
    change total V (fun j => fee L j i)≤6
    omega
  rw [purse,ite_eq_right t]
  exact column_bound g m n

theorem total_cost (g : Minimal L U) {T : List (Fin (d+1))} (a : Axes L T) :
    total T (demand L U) ≤ total T (fun j => purse (singlesAt L j)) := by
  have e : total T (demand L U) ≤ total T (fun i => total T (bill L U i)) := by
    apply total_le
    intro i hi
    exact row_bound g ((a.2 _).mp hi) T (fun j => (a.2 j).mpr)
  rw [transpose] at e
  refine Nat.le_trans e ?_
  apply total_le
  intro i hi
  exact incoming_cost g ((a.2 _).mp hi) a.1

end Ternary.Mynah
