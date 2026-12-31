import Ternary.TraceLineParity

/-! Removing one present coordinate strictly decreases the finite count. -/
namespace Ternary.TraceTurn
open Cycle Lift
set_option maxHeartbeats 10140000
set_option maxRecDepth 10146

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
open Classical in
noncomputable def cost (P : ι → Prop) : List ι → Nat
  | [] => 0
  | i::V => (if P i then 1 else 0)+cost P V

theorem cost_le {P Q : ι → Prop} (h : ∀ i, P i → Q i) (V : List ι) :
    cost P V≤cost Q V := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons j V ih =>
    rw [cost,cost]
    apply Nat.add_le_add _ ih
    split <;> split <;> first | decide | contradiction | exact False.elim (by solve_by_elim)

theorem drop {P Q : ι → Prop} (h : ∀ i, P i → Q i) {j : ι}
    (p : ¬P j) (q : Q j) {V : List ι} (m : j∈V) : cost P V<cost Q V := by
  induction V with
  | nil => simp at m
  | cons i V ih =>
    rw [cost,cost]
    rcases List.mem_cons.mp m with e|w
    · subst i
      rw [ite_eq_right p,ite_eq_left q]
      have z := cost_le h V
      omega
    have z := ih w
    split <;> split <;> first | omega | exact False.elim (by solve_by_elim)

end Ternary.TraceTurn
