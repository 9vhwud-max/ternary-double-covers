import Ternary.JuncoEven

/-! In the new class one small-colour match forces every other match. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}
variable {z : W}

theorem Frame.avoid (r : Frame I L j a z) (n : 5 ≤ (I.erase j).length)
    (hk : k ∈ I.erase j) (hi : i ∈ I.erase j)
    (hx : x ∈ part L j a) (xk : x k ≠ z k) : x i ≠ z i := by
  by_cases ik : i = k
  · subst i;exact xk
  obtain ⟨s,q⟩ := r.normal_cut hk
  have ki := List.mem_of_mem_erase hk
  have jk := (erase_ne r.d hk).symm
  have hj := erase_in jk r.hj
  have u := erase_in ik (List.mem_of_mem_erase hi)
  have v := erase_in (erase_ne r.d hi) u
  have len : 5 ≤ (I.erase k).length := by
    rw [List.length_erase_of_mem ki]
    rwa [List.length_erase_of_mem r.hj] at n
  obtain ⟨t,ts,_⟩ := s.2.2 i u
  have y := s.survives (r.h.slice r.d ki _) (r.d.erase _) (by omega) (r.gc k ki _)
    u hj (erase_ne r.d hi).symm ts q
  have old := (r.core hk).2 i v
  have eq : t = z i := by
    apply Classical.byContradiction;intro bad
    have nc : 4 ≤ ((I.erase k).erase j).length := by
      rw [List.length_erase_of_mem hj];omega
    have f := y.2.unique nc v old bad
    have := y.1.size_eq;omega
  subst t
  have drop := size_drop (cut L k (z k)) j i a (z i)
  have nil : part (part (cut L k (z k)) j a) i (z i) = [] := by
    apply List.length_eq_zero_iff.mp
    change size (part (cut L k (z k)) j a) i (z i) = 0
    omega
  intro e
  obtain ⟨xl,xj⟩ := mem_part.mp hx
  have m : x ∈ part (part (cut L k (z k)) j a) i (z i) :=
    mem_part.mpr ⟨mem_part.mpr ⟨mem_cut.mpr ⟨xl,xk⟩,xj⟩,e⟩
  rw [nil] at m;contradiction

theorem Frame.uniform (r : Frame I L j a z) (n : 5 ≤ (I.erase j).length)
    (hk : k ∈ I.erase j) (hx : x ∈ part L j a) (xk : x k = z k) :
    ∀ i ∈ I.erase j, x i = z i :=
  fun _ hi => Classical.byContradiction fun e => r.avoid n hi hk hx e xk

theorem cheap_sum {M : Fam} (d : I.Nodup)
    (p : ∀ y ∈ M, ∀ i ∈ I, ∀ k ∈ I, x i = y i → x k = y k → i = k) :
    total M (overlapN I x) ≤ 2*M.length := by
  rw [←total_const]
  exact total_le _ _ _ (fun y hy => small_overlap d (p y hy))

theorem Frame.first (r : Frame I L j a z) (hx : x ∈ part L j a)
    (f : ∀ i ∈ I.erase j, x i = z i) :
    total (cut L j a) (overlapN I x) ≤ 2*(cut L j a).length := by
  have v := r.cen.cheap r.norm (r.h.slice r.d r.hj _) (r.d.erase _) r.n (r.gc _ r.hj _)
  apply cheap_sum r.d
  intro y hy i hi k hk u w
  have ne (l) (e : x l = y l) : l ≠ j := by
    intro eq;subst l
    exact (mem_cut.mp hy).2 (e.symm.trans (mem_part.mp hx).2)
  have ui := erase_in (ne i u) hi
  have wk := erase_in (ne k w) hk
  exact v y hy i ui k wk (u.symm.trans (f _ ui)) (w.symm.trans (f _ wk))

end Ternary.Junco
