import Ternary.GoldcrestFork

/-! The endpoint alternative for every mixed cover at or below the threshold. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- An exact obstruction, also in the equality case for a nonempty
ordinary list. Either three occurrences are pairwise disjoint, or
one disagreement can be seen on a single physical line. -/
theorem obstruction (h : DawnMix.Mixed L M) (hp : L ≠ [])
    (hn : L.length+M.length ≤ 2^j) : Scattered L ∨ LocalFork L := by
  by_cases hf : Fork L
  · exact .inr (fork_close (mixed_even h) hf)
  left
  apply Classical.byContradiction
  intro hs
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil L hp
  obtain ⟨C,D,hl,hd,ha,hp',he,ht⟩ := partition hf hs b hb
  have hm : DawnMix.Mixed (C++D) M := by
    intro x
    rw [ht]
    exact h _
  have hw := two_cliques hm hl hd ha
  have : Greylag.live C=1 := by simp [Greylag.live,hp']
  omega

theorem strict (h : DawnMix.Mixed L M) (hp : L ≠ [])
    (hs : ¬Scattered L) (hf : ¬LocalFork L) : 2^j < L.length+M.length := by
  apply Nat.lt_of_not_ge
  exact fun hn => (obstruction h hp hn).elim hs hf

theorem strict_double (h : Double L) (hs : ¬Scattered L) (hf : ¬LocalFork L) :
    2^j < L.length := by
  have hm : DawnMix.Mixed L [] := by intro x; rw [h x];rfl
  have hp : L≠[] := by
    rintro rfl
    have ex : ∃ x : Point j, True := by
      clear h hm hs hf
      induction j with
      | zero => exact ⟨(),trivial⟩
      | succ j ih => obtain ⟨x,_⟩ := ih;exact ⟨(0,x),trivial⟩
    obtain ⟨x,_⟩ := ex
    have := h x
    contradiction
  exact strict hm hp hs hf

end Ternary.Goldcrest
