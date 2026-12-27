import Ternary.NoddyChange

/-! Bound net prices by projected odd sources, including the six-entry case. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def flatRate (s : Nat) := if s=5 then 4 else if s=4 then 6 else 8

theorem low_rate {V : List (Fin d)} (s : singlesAt A j≤5)
    (r : V.length+2≤singlesAt A j) :
    total V (fun i => net (singlesAt A j) (fee A i j)) ≤ 10+2*stake (singlesAt A j) := by
  have g : total V (fun i => net (singlesAt A j) (fee A i j)) ≤
      total V (fun _ => flatRate (singlesAt A j)) := by
    apply total_le
    intro a _
    have t : singlesAt A j≠6 := by omega
    unfold net flatRate
    rw [ite_eq_right t]
    split <;> omega
  rw [total_const] at g
  refine Nat.le_trans g ?_
  unfold flatRate stake
  repeat' first | omega | split

theorem high_rate {V : List (Fin d)} (p : FlareCut.Balanced A) (m : Solo A j)
    (n : V.Nodup) (h : ∀ i∈V, Sends A i j) (s : singlesAt A j=6) :
    total V (fun i => net (singlesAt A j) (fee A i j)) ≤ 10+2*stake (singlesAt A j) := by
  have l := receipts p (Nat.le_of_eq s) m n h
  have g : 2*total V (fun i => net (singlesAt A j) (fee A i j)) ≤
      7*total V (fun i => fee A i j) := by
    rw [←scale_list,←scale_list]
    apply total_le
    intro a _
    rw [s]
    unfold net
    repeat' first | omega | split
  have w : stake (singlesAt A j)=6 := by rw [s];rfl
  omega

theorem column_price (p : FlareCut.Balanced A) (a : Safe A) (m : Solo A j)
    {T : List (Fin d)} (n : T.Nodup) :
    total T (fun i => rateNet A i j) ≤ 10+2*stake (singlesAt A j) := by
  let V := T.filter (fun i => decide (Sends A i j))
  have nv : V.Nodup := List.Pairwise.filter _ n
  have h (i) (hi : i∈V) : Sends A i j := of_decide_eq_true (List.mem_filter.mp hi).2
  have f : (fun i => rateNet A i j) =
      fun i => if Sends A i j then net (singlesAt A j) (fee A i j) else 0 := by
    funext i
    by_cases w : Sends A i j
    · simp [rateNet,raw,w]
    rw [(no_edge w).2,ite_eq_right w]
  rw [f,Motmot.weighted]
  have g := a j
  by_cases s : singlesAt A j=6
  · exact high_rate p m nv h s
  exact low_rate (by omega) (incoming_bound p m nv h)

end Ternary.Noddy
