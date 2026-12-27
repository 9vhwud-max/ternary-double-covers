import Ternary.MynahLift

/-! At least one third of the separate rich set at the ceiling. -/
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


theorem new_budget (g : Minimal L U) {T : List (Fin (d+1))} (a : Axes L T)
    (s : ∀ i∈T, singlesAt L i≤6) :
    2*gap L U*T.length + total T (Motmot.extra L U) + total T (premium L) +
      total T (fun i => scarce (singlesAt L i)) ≤
      3*total T (fun i => sixPay (singlesAt L i)) := by
  have hi : total T (fun _ => 3) + total T (fun _ => 2*gap L U) +
      total T (Motmot.extra L U) + total T (premium L) ≤ total T (demand L U) := by
    rw [←total_plus,←total_plus,←total_plus]
    apply total_le
    intro i m
    have h : Separate L (Solo L) i ∨ singlesAt L i≤8 := Or.inr (Nat.le_trans (s i m) (by decide))
    unfold Motmot.demand
    rw [ite_eq_left h,g.ledger]
    omega
  rw [total_const,total_const] at hi
  have lo : total T (fun i => purse (singlesAt L i)) + total T (fun i => scarce (singlesAt L i)) ≤
      total T (fun _ => 3) + 3*total T (fun i => sixPay (singlesAt L i)) := by
    rw [←total_plus,←scale_list,←total_plus]
    apply total_le
    intro i m
    exact Nat.le_of_eq (purse_eq _ (s i m))
  rw [total_const] at lo
  have := total_cost g a
  omega

theorem strong_scarcity {R : List (Fin d)} {E : Fin d → Fin d → Prop}
    (_h : Account A R E) (e : total R (due A R)≤total R (fun i => purse (singlesAt A i)))
    (s : ∀ i∈R, singlesAt A i≤6) :
    total R (fun i => scarce (singlesAt A i)) + total R (bonusAt A R) ≤
      3*total R (fun i => sixPay (singlesAt A i)) := by
  have hi : total R (fun _ => 3) + total R (bonusAt A R) ≤ total R (due A R) := by
    rw [←total_plus]
    apply total_le
    intro i m
    have := s i m
    unfold Motmot.bonusAt Motmot.due
    repeat' first | omega | split
  have lo : total R (fun i => purse (singlesAt A i)) + total R (fun i => scarce (singlesAt A i)) ≤
      total R (fun _ => 3) + 3*total R (fun i => sixPay (singlesAt A i)) := by
    rw [←total_plus,←scale_list,←total_plus]
    apply total_le
    intro i m
    exact Nat.le_of_eq (purse_eq _ (s i m))
  omega

theorem third (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d)
    (s : ∀ i, Rich A i → singlesAt A i≤6)
    (q : ∀ i, Rich A i → Separate A (Rich A) i) :
    ∃ R : List (Fin d), R.Nodup ∧ 4≤R.length ∧ (∀ i∈R, Rich A i) ∧
      R.length + total R (fun i => scarce (singlesAt A i)) ≤
        3*total R (fun i => sixPay (singlesAt A i)) := by
  obtain ⟨R,E,g,b⟩ := strong_account (locate h hp hn)
  refine ⟨R,g.once,g.four,g.rich,?_⟩
  have e := strong_scarcity g b (fun i m => s i (g.rich i m))
  have w : total R (fun _ => 1) ≤ total R (bonusAt A R) := by
    apply total_le
    intro i m
    have t : Separate A (fun x => x∈R) i := by
      intro b hb u j hj
      exact q _ (g.rich _ m) _ hb u _ (g.rich _ hj)
    simp [bonusAt,t]
  rw [total_const,Nat.one_mul] at w
  omega

end Ternary.Mynah
