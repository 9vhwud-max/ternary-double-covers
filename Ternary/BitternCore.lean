import Ternary.BitternRaise

/-! Trim all charges through the suspended axis and descend back to the original dimension. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Hazel (rise atop doublet_sum atop_one atop_pair twins rise_X rise_Xij rise_hits rise_zero rise_next)
open Spruce (Ten)
open Ibis hiding degree
open Wagtail hiding ledger room
open Magpie
open Finch
variable {d : Nat} {L : List (Box d)} {A : List (Box (d+1))}
variable {s i j k : Fin d} {o : Fin d → Z}
open Skylark (trim six_trim core_demand)

theorem core (H : Hub L s o) :
    3*(8*(d-1)*(d-2)) ≤ 3*plane (seen L s) + sumT (trim L s (Finch.pay L s)) := by
  have p := monoT (F:=Six (trim L s (net L s o)))
    (G:=fun i j k => 2*trim L s (Finch.pay L s) i j k) (by
    intro i j k
    rw [six_trim]
    unfold trim
    split
    · exact Nat.zero_le _
    exact budget H i j k)
  rw [Myrtle.mulT,six_total] at p
  have u := core_demand (L:=L) (A:=net L s o) s (fun a b => net_paid H a b)
  omega

abbrev cut (A : List (Box (d+1))) := trim A 0 (Finch.pay A 0)

theorem cut12 (A : List (Box (d+1))) (i j k : Fin (d+1)) :
    cut A i j k=cut A j i k := by
  unfold cut trim Finch.pay
  rw [Finch.price12 A 0 i j k,Xij_symm A i j]
  grind

theorem cut23 (A : List (Box (d+1))) (i j k : Fin (d+1)) :
    cut A i j k=cut A i k j := by
  unfold cut trim Finch.pay
  rw [Finch.price23 A 0 i j k,Xij_symm A j k]
  grind

theorem after {i : Fin (d+1)} (e : i≠0) : ∃ j : Fin d, j.succ=i := by
  cases i using Fin.cases with
  | zero => exact (e rfl).elim
  | succ j => exact ⟨j,rfl⟩

theorem cut0 (H : Raised L A) (i j : Fin (d+1)) : cut A 0 i j=0 := by
  by_cases u : Distinct (0:Fin (d+1)) i j
  · obtain ⟨i,rfl⟩ := after u.1.symm
    obtain ⟨j,rfl⟩ := after u.2.1.symm
    have e : i≠j := fun e => u.2.2 (congrArg Fin.succ e)
    by_cases a : Xij L i j=0
    · simp [cut,trim,Finch.pay,Finch.price,H.isolated,H.edges,H.star e,a,present,charge3]
    simp [cut,trim,H.edges,show 0<Xij L i j from by omega]
  unfold Distinct at u
  simp only [cut,trim,Finch.pay,ite_eq_right u,ite_self]

theorem sum_tail (f : Fin (d+1) → Nat) (z : f 0=0) :
    sumI f=sumI fun i : Fin d => f i.succ := by
  rw [sumI,z,Nat.zero_add]

theorem noCharge (f : Fin d → Nat) (z : ∀ i, f i=0) : sumI f=0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [sum_tail f (z 0)]; exact ih _ (fun i => z _)

theorem reduce3 (H : Raised L A) :
    sumT (cut A)=sumT (fun i j k : Fin d => cut A i.succ j.succ k.succ) := by
  unfold sumT
  rw [sum_tail _ (noCharge _ (fun i => noCharge _ (cut0 H i)))]
  apply congrArg sumI; funext i
  rw [sum_tail _ (noCharge _ (fun j => (cut12 A _ 0 j).trans (cut0 H _ j)))]
  apply congrArg sumI; funext j
  apply sum_tail
  rw [cut23,cut12,cut0 H]

theorem reduce2 (H : Raised L A) :
    plane (seen A 0)=plane (fun i j : Fin d => seen A 0 i.succ j.succ) := by
  have z (i : Fin (d+1)) : seen A 0 0 i=0 := by simp [seen,H.isolated]
  unfold plane
  rw [sum_tail _ (noCharge _ z)]
  apply congrArg sumI; funext i
  exact sum_tail _ ((seen_rev A 0 i.succ 0).trans (z _))

end Ternary.Bittern
