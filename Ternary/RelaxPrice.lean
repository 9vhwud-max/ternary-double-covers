import Ternary.RelaxBlocks

/-! Price the simultaneous class without assuming that the parts
are separated by the projection graph. The first tests require
neither field independence nor local activity indicators. -/
namespace Ternary.Active.Refine.Cascade.Relax
open Lower Chart Block
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n} {k : Fin n}

private theorem rate (cov : Double L) (w : Five L) (s : Marked L c) (k : Fin n) :
    10*V L c (solo k) ≤ 11*N L c (solo k) ∧
    10*V L c (residual k) ≤ 11*N L c (residual k) :=
  ⟨local_cost cov w (singles s k).1,local_cost cov w (singles s k).2⟩

theorem census_bound (cov : Double L) (w : Five L) (s : Marked L c) (k : Fin n) :
    10*4^d + 12*V L c idle + 2*V L c manyOn ≤ 11*(2^d * L.length) := by
  obtain ⟨a,b,p,q⟩ := volumes L c k
  have := rate cov w s k
  have := together cov w s
  have := idle_price cov c
  omega

theorem spread (cov : Double L) (w : Five L) (s : Marked L c) (pos : 0<n)
    (h : V L c one ≤ 11*V L c idle + V L c manyOn) : 2^d ≤ L.length := by
  let k : Fin n := ⟨0,pos⟩
  have b := census_bound cov w s k
  have e : V L c (solo k) + V L c (residual k) = V L c one := by
    unfold V; rw [←census_add,funext (fun x => (states L c x k).2.1)]
  obtain ⟨a,_,p,_⟩ := volumes L c k
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

/-- A chosen part may be large if its own width is at most four.
The modular cases require the inactivity of its complement to be
constant on its fibres, but make no other independence assumption. -/
theorem pivot (cov : Double L) (w : Five L) (s : Marked L c)
    (h : (Outer.Width L (piece c k) 4 ∧
          V L c (residual k) ≤ 11*V L c idle + V L c manyOn) ∨
        (Whole L c k ∧ size (rest c k) ≤ 7 ∧
          61*V L c (residual k) ≤ 220*V L c idle + 61*V L c manyOn) ∨
        (Whole L c k ∧ size (rest c k) = 5 ∧
          32*V L c (residual k) ≤ 77*V L c (other k) + 32*V L c manyOn)) :
    2^d ≤ L.length := by
  obtain ⟨a,b,p,q⟩ := volumes L c k
  have := rate cov w s k
  have := together cov w s
  have := idle_price cov c
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  rcases h with ⟨small,b⟩|⟨e,sz,b⟩|⟨e,sz,b⟩
  · have := narrow cov s small; omega
  · have := whole_price cov e sz; omega
  · have := whole_five cov e sz; omega

/-- A scaled application of the selector permits different tradeoffs
between completely inactive and simultaneously active volume. -/
theorem choose (loc : LocalBits L c) (pos : 0 < n) (a : Nat) :
    ∃ k, 2*a*V L c (residual k) ≤ 2*(a*a)*V L c idle + V L c manyOn := by
  let S (i) := V L c (solo i)
  let W (i) := V L c (inc i)
  have s : sumI S = V L c one := by
    unfold S V
    rw [←census_sumI 1 1 (fun i x => solo i (sig L c x))]
    apply congrArg (census 1 1); funext x
    unfold solo one; split
    · next e => exact e
    exact sumI_zero _
  have w : sumI W ≤ 2 * V L c manyOn := by
    unfold W V
    rw [←census_sumI 1 1 (fun i x => inc i (sig L c x)),←census_mul]
    apply census_mono
    intro x
    unfold inc manyOn
    by_cases q : Block.tally (sig L c x) = 2
    · simp only [q,ite_true,Nat.le_refl,Nat.mul_one]; exact Nat.le_of_eq q
    simp only [ite_eq_right q,sumI_zero,Nat.zero_le]
  have fact (i) : S i*(sumI S - S i) = V L c idle * W i := by rw [s]; exact pair_rate loc i
  have u (i) : 2*a*S i * (sumI (fun j => 2*a*S j) - 2*a*S i) ≤
      (a*a*V L c idle)*(4*W i) := by
    rw [sumI_mul,←Nat.mul_sub,Nat.mul_mul_mul_comm,fact]
    apply Nat.le_of_eq
    rw [show 4=2*2 by decide]; ac_rfl
  obtain ⟨k,b⟩ := Outer.top_solo (I:=a*a*V L c idle) (H:=4*V L c manyOn)
    pos (fun j => 2*a*S j) (fun j => 4*W j) u (by rw [sumI_mul]; omega)
  have e : S k + V L c (residual k) = sumI S := by
    rw [s]; unfold S V; rw [←census_add,funext (fun x => (states L c x k).2.1)]
  rw [sumI_mul,←Nat.mul_sub,←e,Nat.add_sub_cancel_left] at b
  refine ⟨k,?_⟩
  rw [Nat.mul_assoc 2 (a*a)]
  omega

theorem separated (cov : Double L) (pos : 0 < n) (w : Five L) (loc : LocalBits L c)
    (a : ∀ k, size (rest c k) ≤ 7 ∨ Outer.Width L (piece c k) 4 ∨
      V L c (solo k) ≤ 10 * V L c idle) : 2^d ≤ L.length := by
  obtain ⟨k,b⟩ := choose loc pos 1
  have s := marked_of loc
  rcases a k with m|n|u
  · exact pivot cov w s (k:=k) (.inr (.inl ⟨whole_of loc k,m,by omega⟩))
  · exact pivot cov w s (k:=k) (.inl ⟨n,by omega⟩)
  have e : V L c (solo k) + V L c (residual k) = V L c one := by
    unfold V; rw [←census_add,funext (fun x => (states L c x k).2.1)]
  exact spread cov w s pos (by omega)

theorem seven (cov : Double L) (pos : 0 < n) (w : Five L) (loc : LocalBits L c)
    (sz : ∀ k, size (rest c k) ≤ 7) :
    41 * 2^d ≤ 40 * L.length := by
  obtain ⟨k,h⟩ := choose loc pos 1
  obtain ⟨a,b,p,q⟩ := volumes L c k
  have s := marked_of loc
  have := rate cov w s k
  have := together cov w s
  have := idle_price cov c
  have := whole_price cov (whole_of loc k) (sz k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

theorem five (cov : Double L) (pos : 0 < n) (w : Five L) (loc : LocalBits L c)
    (sz : ∀ k, size (rest c k) = 5) :
    17 * 2^d ≤ 16 * L.length := by
  obtain ⟨k,h⟩ := choose loc pos 3
  obtain ⟨a,b,p,q⟩ := volumes L c k
  have s := marked_of loc
  have := rate cov w s k
  have := together cov w s
  have := idle_price cov c
  have := whole_five cov (whole_of loc k) (sz k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

end Ternary.Active.Refine.Cascade.Relax
