import Ternary.FlycatcherSheet

/-! Merging the common three-way bill before descending. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem nothing_extra (R : List (Sheet (j+1))) (h : ∀ e∈R, e.1≠none) :
    total R extra=0 := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    rw [total_cons,ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    simp [extra,h e List.mem_cons_self]

/-- Only one copy of the common three-way sheet has to travel. -/
theorem trim (R : List (Sheet (j+1))) (h : Compact R) :
    ∃ Q : List (Sheet (j+1)), Q.length≤R.length ∧
       (∀ e, e∈Q ↔ e∈R) ∧ total Q extra≤1 := by
  induction R with
  | nil => exact ⟨[],Nat.le_refl _,fun _ => Iff.rfl,Nat.zero_le _⟩
  | cons e R ih =>
    obtain ⟨Q,hs,ht,hu⟩ := ih (fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    by_cases he : e∈Q
    · have hm (f) : f∈Q ↔ f∈e::R := by
        rw [List.mem_cons,←ht]
        exact ⟨Or.inr,fun w => w.elim (fun eq => eq.symm ▸ he) id⟩
      exact ⟨Q,by rw [List.length_cons];omega,hm,hu⟩
    refine ⟨e::Q,by simp [hs],fun f => by simp only [List.mem_cons,ht],?_⟩
    rw [total_cons]
    by_cases hw : e.1=none
    · have hx (f) (hf : f∈Q) : f.1 ≠ none := by
        intro h0
        have hz := h e List.mem_cons_self f (List.mem_cons_of_mem _ ((ht f).mp hf)) hw h0
        have hy : e=f := Prod.ext (hw.trans h0.symm) hz
        exact he (hy.symm ▸ hf)
      rw [nothing_extra Q hx]
      simp [extra,hw]
    simp [extra,hw,hu]

theorem compress (R : List (Sheet (j+1))) (h : Compact R) :
    ∃ Q : List (Sheet (j+1)), (∀ e, e∈Q ↔ e∈R) ∧
      Greylag.four (fun u => (cutSheets u Q).length) ≤ 2*R.length+1 := by
  obtain ⟨Q,hs,ht,hu⟩ := trim R h
  exact ⟨Q,ht,by rw [sheet_total]; omega⟩

end Ternary.Flycatcher
