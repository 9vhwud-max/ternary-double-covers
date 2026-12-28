import Ternary.RollerCold

/-! At most three free slots and one warm free slot force a light letter sum. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem minimum (E : List (Sheet (j+1))) (v) : openCount E≤count E v := by
  unfold openCount count
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    by_cases q : e.1=none
    · simp [extra,cutSheets,admits,q];omega
    rw [total_cons,extra,ite_eq_right q,Nat.zero_add,cutSheets]
    split
    · rw [List.length_cons];omega
    exact ih

theorem two_counts (g : Simple E) (v x : Fin 3) (ne : v≠x) :
    count E v+count E x≤E.length+openCount E := by
  have := letters_sum g
  have := minimum E 0
  have := minimum E 1
  have := minimum E 2
  have d : ∀ v x : Fin 3, v≠x →
      (v=0 ∧ x=1) ∨ (v=0 ∧ x=2) ∨ (v=1 ∧ x=0) ∨ (v=1 ∧ x=2) ∨
      (v=2 ∧ x=0) ∨ (v=2 ∧ x=1) := by decide
  rcases d v x ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem light_letters (ih : Room j 5 4 4)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤5) (w : R.length≤4)
    (a : openCount R≤1) (t : openCount E+openCount R≤3) :
    Letters E R 4 := by
  by_cases f : ∃ x, 5≤count E x+count R x ∨ 4≤count R x
  · obtain ⟨x,hx⟩ := f
    apply marked_cut (a:=4) (b:=0) x
    · exact step_room ih g h x (by have := top E x;have := top R x;omega)
        (by have := top R x;omega)
    intro v hv
    have := two_counts g v x hv
    have := two_counts h v x hv
    have := top E x
    have := top R x
    have := top E v
    exact step_room (short_room j) g h v (by omega) (by omega)
  have r : Letters E R (3*1) := by
    apply level
    intro x
    have p : ¬(5≤count E x+count R x ∨ 4≤count R x) := fun b => f ⟨x,b⟩
    exact step_room (almost_four j) g h x (by omega) (by omega)
  obtain ⟨l,u,z⟩ := r
  exact ⟨l,by omega,z⟩

end Ternary.Roller
