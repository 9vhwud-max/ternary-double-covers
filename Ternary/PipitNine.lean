import Ternary.PipitHoles

/-! Affine holes force precisely nine point masks. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem since_hit (h : Fits I L M) (hb : b ∈ M) (a : lit I b x = 1) :
    freq I L x = 0 := by
  have := attended hb I x
  have := h x;omega

theorem inside_mask (b : Crate) : ∃ x : W, ∀ i, (b i).hit (x i) = 1 := by
  have a (i) : ∃ v, (b i).hit v = 1 := by
    cases b i <;> rename_i w <;> revert w <;> decide +kernel
  exact ⟨fun i => Classical.choose (a i),fun i => Classical.choose_spec (a i)⟩

theorem lit_pos (w : ∀ i ∈ I, (b i).hit (x i) = 1) : lit I b x = 1 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [lit,w i List.mem_cons_self,ih (fun _ hi => w _ (List.mem_cons_of_mem i hi)),Nat.one_mul]

theorem only_point (q : IsAffine I L) (d : I.Nodup) (h : Fits I L M) (hb : b ∈ M)
    (hi : i ∈ I) : span (b i) = 1 := by
  cases e : b i with
  | one => rfl
  | omitOne a =>
    obtain ⟨x,g⟩ := inside_mask b
    obtain ⟨v,w,n,m,ne⟩ := twoOthers a
    have p (u : Z) (s : u ≠ a) : freq I L (FiberPair.put x i u) = 0 := by
      apply since_hit h hb;apply lit_pos
      intro k hk
      by_cases r : i=k
      · subst k;simp [FiberPair.put,e,Side.hit,s]
      simp [FiberPair.put,r,g]
    have z := no_adjacent d q hi (p v n) (p w m) (by
      intro k _ ne;simp [FiberPair.put,Ne.symm ne])
    simp [FiberPair.put] at z
    exact False.elim (ne z)

theorem unit_cost (q : IsAffine I L) (d : I.Nodup) (h : Fits I L M) (hb : b ∈ M) :
    bulk I b = 1 := by
  have u {J : Ax} (s : J ⊆ I) : bulk J b = 1 := by
    induction J with
    | nil => rfl
    | cons i J ih =>
      rw [bulk,only_point q d h hb (s List.mem_cons_self),Nat.one_mul]
      exact ih (fun _ hj => s (List.mem_cons_of_mem _ hj))
  exact u fun _ e => e

theorem nine_masks (q : IsAffine I L) (d : I.Nodup) (h : Fits I L M) : M.length = 9 := by
  have a := h.volume d
  rw [total_eq (f:=bulk I) (g:=fun _ => 1) (fun _ hb => unit_cost q d h hb),
    total_const,q.size.1,q.size.2] at a
  omega

theorem affine_paid (q : IsAffine I L) (d : I.Nodup) : Paid I L 1 := by
  intro M h
  have a := h.account d (by rw [q.size.2];decide)
  rw [nine_masks q d h,q.size.1,q.size.2] at a
  rw [q.size.1];omega

end Ternary.Pipit
