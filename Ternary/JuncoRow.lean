import Ternary.JuncoUniform

/-! The exact intersection sum rules out a word at every small colour. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}
variable {z : W}

theorem Frame.other_two (r : Frame I L j a z) (n : 5 ≤ (I.erase j).length)
    (hk : k ∈ I.erase j) (f : ∀ i ∈ I.erase j, x i = z i) :
    total (cut (part L j a) k (z k)) (overlapN I x) ≤ 4 := by
  have s : (cut (part L j a) k (z k)).length = 2 := by
    rw [←part_cut];exact (r.normal_cut hk).2
  rw [show 4 = 2*(cut (part L j a) k (z k)).length by rw [s]]
  apply cheap_sum r.d
  intro y hy i hi l hl u v
  obtain ⟨ym,yk⟩ := mem_cut.mp hy
  have eq (t) (ht : t ∈ I) (w : x t = y t) : t = j := by
    apply Classical.byContradiction;intro ne
    have a := erase_in ne ht
    exact r.avoid n hk a ym yk (w.symm.trans (f _ a))
  exact (eq i hi u).trans (eq l hl v).symm

theorem Frame.same (r : Frame I L j a z) (n : 5 ≤ (I.erase j).length)
    (hk : k ∈ I.erase j) (hx : x ∈ part L j a) (f : ∀ i ∈ I.erase j, x i = z i) :
    total (part (part L j a) k (z k)) (overlapN I x) =
      2^I.length * size (part L j a) k (z k) := by
  rw [size,←total_const]
  apply total_eq
  intro y hy
  obtain ⟨ym,yv⟩ := mem_part.mp hy
  apply same_overlap r.d
  intro i hi
  by_cases ij : i = j
  · subst i;exact (mem_part.mp hx).2.trans (mem_part.mp ym).2.symm
  have u := erase_in ij hi
  exact (f _ u).trans (r.uniform n hk ym yv _ u).symm

theorem wide_gap (d : Nat) (n : 5 ≤ d) : 4*d < 2^d := by
  induction n with
  | refl => decide
  | @step j h ih => have bound : 5 ≤ j := h;rw [Nat.pow_succ];omega

theorem Frame.two (r : Frame I L j a z) : size L j a = 2 := by
  have v := len_cut L j a
  have t := r.norm.2.1
  have f := List.length_erase_of_mem r.hj
  have m := r.wide a
  have q := r.n
  by_cases five : I.length = 5
  · have := atMostTen r.h r.d five;omega
  have n : 5 ≤ (I.erase j).length := by omega
  obtain ⟨k,hk,_⟩ := beyond (r.d.erase j) [] (by simp;omega)
  have e := len_cut (part L j a) k (z k)
  rw [←part_cut] at e
  have count := (r.normal_cut hk).2
  unfold size at m count ⊢
  by_cases sm : size (part L j a) k (z k) = 0
  · omega
  have ne : part (part L j a) k (z k) ≠ [] := by
    intro err;exact sm (List.length_eq_zero_iff.mpr err)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨xa,xk⟩ := mem_part.mp hx
  have same := r.uniform n hk xa xk
  have sum := row r.h r.d (mem_part.mp xa).1
  rw [←FiberPair.split _ L j a,←FiberPair.split _ (part L j a) k (z k),
    r.same n hk xa same] at sum
  have ub := r.other_two n hk same
  have ub' := r.first xa same
  have lb : (cut L j a).length ≤ total (cut L j a) (overlapN I x) := by
    simpa only [total_const,Nat.one_mul] using total_le (cut L j a)
      (fun _ => 1) (overlapN I x) (fun y _ => ov_pos r.d x y)
  have gap := wide_gap I.length (by omega)
  by_cases one : size (part L j a) k (z k) = 1
  · rw [one,Nat.mul_one] at sum;omega
  have bad := Nat.mul_le_mul_left (2^I.length)
    (show 2 ≤ size (part L j a) k (z k) by omega)
  omega

end Ternary.Junco
