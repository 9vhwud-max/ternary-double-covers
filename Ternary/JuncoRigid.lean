import Ternary.JuncoCentre

/-! Every occurrence has a fixed intersection sum. A repeated projection consumes all of it. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem row (h : Valid I L) (d : I.Nodup) (hx : x ∈ L) :
    total L (overlapN I x) = 2*2^I.length := by
  have u : (fun w => hitOn I x w * freq I L w) = (fun w => 2 * hitOn I x w) := by
    funext w
    have q := inside hx I w
    have e := h w
    rcases hit_bit I x w with w0|w1
    · simp [w0]
    · rw [show freq I L w = 2 by omega,w1]
  rw [←wt_hit I d x,←wt_scale,←u]
  simp only [freq,←total_scale,wt_total I L (fun w b => hitOn I x w * hitOn I b w)]
  rfl

theorem same_overlap (d : I.Nodup) (s : ∀ i ∈ I, x i = y i) :
    overlapN I x y = 2^I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [ov_cons d,ite_eq_left (s i List.mem_cons_self),
      ih (List.nodup_cons.mp d).2 (fun k hk => s k (List.mem_cons_of_mem _ hk)),
      List.length_cons,Nat.pow_succ']

theorem small_overlap (d : I.Nodup)
    (s : ∀ i ∈ I, ∀ j ∈ I, x i = y i → x j = y j → i = j) :
    overlapN I x y ≤ 2 := by
  have one {J : Ax} (dn : J.Nodup) (e : ∀ i ∈ J, x i ≠ y i) :
      overlapN J x y = 1 := by
    induction J with
    | nil => rfl
    | cons i J ih =>
      rw [ov_cons dn,ite_eq_right (e i List.mem_cons_self),Nat.one_mul]
      exact ih (List.nodup_cons.mp dn).2 (fun k hk => e k (List.mem_cons_of_mem _ hk))
  induction I with
  | nil => exact Nat.le_succ _
  | cons i I ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rw [ov_cons d]
    split
    next u =>
      rw [one b (by
        intro k hk t
        have g := s i List.mem_cons_self k (List.mem_cons_of_mem _ hk) u t
        exact a (g.symm ▸ hk))];decide
    next =>
      rw [Nat.one_mul]
      exact ih b (fun k hk l hl =>
        s k (List.mem_cons_of_mem _ hk) l (List.mem_cons_of_mem _ hl))

theorem thin (h : Valid I L) (d : I.Nodup) (_hi : i ∈ I)
    (e : ∃ u ∈ L, u i ≠ a)
    (r : ∀ k ∈ I.erase i, ∃ v, ∀ x ∈ L, x i = a → x k = v) :
    size L i a ≤ 1 := by
  by_cases em : part L i a = []
  · simp [size,em]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ em
  have u : total (part L i a) (overlapN I x) = 2^I.length * size L i a := by
    rw [size,←total_const]
    apply congrArg List.sum;apply List.map_congr_left
    intro y hy
    obtain ⟨xl,xv⟩ := mem_part.mp hx
    obtain ⟨yl,yv⟩ := mem_part.mp hy
    apply same_overlap d
    intro k hk;by_cases ki : k = i
    · subst k;exact xv.trans yv.symm
    obtain ⟨_,f⟩ := r k (erase_in ki hk)
    exact (f x xl xv).trans (f y yl yv).symm
  have v := FiberPair.split (overlapN I x) L i a
  rw [row h d (mem_part.mp hx).1,u] at v
  have pos : (cut L i a).length ≤ total (cut L i a) (overlapN I x) := by
    simpa only [total_const,Nat.one_mul] using
      total_le (cut L i a) (fun _ => 1) (overlapN I x) (fun y _ => ov_pos d x y)
  obtain ⟨w,hw,c⟩ := e
  have f := List.length_pos_of_mem (mem_cut.mpr ⟨hw,c⟩)
  apply Nat.le_of_not_gt;intro z
  have t := Nat.mul_le_mul_left (2^I.length) z
  change 2^I.length*2 ≤ _ at t
  omega

end Ternary.Junco
