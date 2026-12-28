import Ternary.HillmynaSorted

/-! A three-slot star whenever none of the letters earns a bonus. -/
namespace Ternary.Hillmyna
open Lower Chart
set_option maxHeartbeats 2720000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid Petronia
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- All star occurrences are already visible at one of the letters. -/
theorem subsumed (mono : ∀ i, ¬Many (crop (some i) B)) :
    ∃ T, Uses (crop none B) T ∧ T.length≤3 := by
  have hh (i) : ∃ e : Sheet d, ∀ b∈crop (some i) B, Matches e b :=
    Classical.byContradiction (mono i)
  obtain ⟨e,he⟩ := hh 0
  obtain ⟨f,hf⟩ := hh 1
  obtain ⟨g,hg⟩ := hh 2
  refine ⟨[e,f,g],?_,by simp⟩
  intro t ht
  obtain ⟨a,ha,hv,rfl⟩ := retained ht
  have all (s : Side) (h : shows none s=1) :
      shows (some 0) s=1 ∨ shows (some 1) s=1 ∨ shows (some 2) s=1 := by
    cases s <;> rename_i i <;> revert i <;> decide
  rcases all _ hv with h|h|h
  · exact ⟨e,by simp,he _ (crop_mem ha _ h)⟩
  · exact ⟨f,by simp,hf _ (crop_mem ha _ h)⟩
  exact ⟨g,by simp,hg _ (crop_mem ha _ h)⟩

noncomputable def bonus (L : List (Box d)) : Nat := if Many L then 1 else 0

noncomputable def litTotal (B : List (Box (d+1))) :=
  bonus (crop (some 0) B)+bonus (crop (some 1) B)+bonus (crop (some 2) B)

theorem bonus_step (hs : Even L) (hd : Uses L T) (ht : Filled [L] M [])
    (hk : T.length≤4) : 2^d+Greylag.live L+bonus L≤L.length+M.length := by
  unfold bonus
  split
  · rename_i hm
    rw [one_pos hm]
    exact strength d hs hd ht hk hm
  exact plain_price hs hd ht hk

theorem lit_or_low (B : List (Box (d+1))) :
    1≤litTotal B ∨ ∃ T, Uses (crop none B) T ∧ T.length≤3 := by
  by_cases h : ∃ i, Many (crop (some i) B)
  · obtain ⟨i,hi⟩ := h
    left
    have hb : bonus (crop (some i) B)=1 := by simp [bonus,hi]
    have all : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
    unfold litTotal
    rcases all i with rfl|rfl|rfl <;> omega
  exact .inr (subsumed (fun i hi => h ⟨i,hi⟩))

end Ternary.Hillmyna
