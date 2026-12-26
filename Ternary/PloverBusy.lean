import Ternary.PloverMeter

/-! Detect a failed unanimous direction without resampling that direction. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

noncomputable def busy (L : List (Box d)) (I : List (Fin d)) (v : Window d) : Nat := by
  classical
  exact if ∃ w, shares I v w ∧ units L w ≠ [] then 1 else 0

theorem busy_le (L : List (Box d)) (v : Window d) (hj : I ⊆ J) :
    busy L I v ≤ busy L J v := by
  classical
  unfold busy
  split
  · next h =>
    obtain ⟨w,hw,hn⟩ := h
    rw [ite_eq_left (show ∃ w, shares J v w ∧ units L w ≠ [] from ⟨w,hw.restrict hj,hn⟩)]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem bad_child {v : Window d} {i : Fin d} (h0 : axis v i = none)
    (hn : ¬Clean L I v i) : busy L (I.erase i) v = 1 := by
  classical
  unfold busy
  apply ite_eq_left; apply Classical.byContradiction; intro h
  apply hn
  intro w hw he
  apply Classical.byContradiction; intro hw'
  refine h ⟨w,?_,hw'⟩
  intro j hj
  by_cases e : j=i
  · subst j; rw [he,h0]
  exact hw j (fun g => hj ((List.mem_erase_of_ne e).mpr g))

def inflate (i : Fin d) (f : Weight d) (v : Window d) :=
    f (put v i none) + sum3 (fun z => f (child v i z))

theorem busy_step (L : List (Box d)) (i : Fin d) (I : List (Fin d)) (v : Window d) :
    busy L (i::I) v ≤ inflate i (busy L I) v := by
  classical
  by_cases h : ∃ w, shares (i::I) v w ∧ units L w ≠ []
  · obtain ⟨w,hw,hz⟩ := h
    have hp : shares I (put v i (axis w i)) w := by
      intro j hj
      by_cases e : i=j
      · subst j; rw [axis_put_self]
      rw [axis_put_other _ i j _ e]
      exact hw j (by simp [hj,Ne.symm e])
    have hg : busy L I (put v i (axis w i))=1 := by
      unfold busy; apply ite_eq_left; exact ⟨w,hp,hz⟩
    have hl : busy L (i::I) v ≤ 1 := by unfold busy; split <;> omega
    have ht (z : Cut) : z=none ∨ z=some 0 ∨ z=some 1 ∨ z=some 2 := by
      cases z with
      | none => simp
      | some k => have : k=0 ∨ k=1 ∨ k=2 := by omega
                  simpa using this
    simp only [inflate,sum3,child]
    rcases ht (axis w i) with e|e|e|e <;> rw [e] at hg <;> omega
  · simp [busy,h]

end Ternary.Plover
