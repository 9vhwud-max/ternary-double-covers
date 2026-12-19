import Ternary.SupportCodeCount

/-!
# Pair-support codes and the strict threshold

The first list has multiplicity one and the second multiplicity two.
Only the supports of the first list must lie in the code. No constraints
on the omitted or singleton letters are imposed.
-/
namespace Ternary.SupportCode
open Lower Chart
variable {d : Nat} {S M : List (Box d)}

/-- Trace of size two, detected modulo four since all nonzero trace
sizes are powers of two. -/
def twoHit (c : Window d) (b : Box d) := if vol c b % 4 = 2 then 1 else 0

private theorem residues (b : Box d) (c : Window d) :
    vol c b % 4 ≠ 3 ∧ (dot (support b) c = false → vol c b % 4 ≠ 2) ∧
      (dot (support b) c = true → vol c b % 2 = 0) := by
  induction d with
  | zero => simp [vol,dot]
  | succ n ih =>
    have := ih b.2 c.2
    cases e : b.1 with
    | one v | omitOne v =>
      cases z : c.1 with
      | none =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
          cases hd : dot (support b.2) c.2 <;>
          simp [vol,dot,support,e,z,hd,pairBit,overlap,Side.hit] at * <;> omega
      | some i =>
        by_cases hi : i=v <;> simp [vol,dot,support,e,z,pairBit,overlap,Side.hit,hi,this] <;> exact this.2

theorem reduce (L : List (Box d)) (c : Window d) :
    total L (vol c) % 4 = (total L (oddHit c) + 2*total L (twoHit c)) % 4 := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    have := (residues b c).1
    simp only [total_cons]
    unfold oddHit twoHit at *
    split <;> omega

private theorem pointwise (h : ∀ p, tally S p + 2*tally M p = 2)
    (c : Window d) (safe : total S (twoHit c) % 2 = 0) :
    2 ≤ total S (oddHit c) + 2*total M (oddHit c) := by
  have hv := mass_two c
  rw [← show (fun p => tally S p + 2*tally M p) = (fun _ => 2) from funext h,
    mass_add, mass_mul, mass_tally, mass_tally] at hv
  have := reduce S c
  have := reduce M c
  omega

/-- Any weighting of the windows is allowed, provided an even number
of two-point traces is seen wherever the weight is positive. -/
theorem weighted_windows (h : ∀ p, tally S p + 2*tally M p = 2)
    (W : Window d → Nat) (safe : ∀ c, W c ≠ 0 → total S (twoHit c) % 2 = 0) :
    2*census 1 1 W ≤
      total S (fun b => census 1 1 (fun c => W c * oddHit c b)) +
      2*total M (fun b => census 1 1 (fun c => W c * oddHit c b)) := by
  have aux (c : Window d) : 2*W c ≤
      total S (fun b => W c * oddHit c b) + 2*total M (fun b => W c * oddHit c b) := by
    by_cases hz : W c = 0
    · simp [hz]
    rw [total_scale,total_scale]
    have := Nat.mul_le_mul_left (W c) (pointwise h c (safe c hz))
    grind
  have ht := census_mono 1 1 aux
  rw [census_mul,census_add,census_mul,census_total,census_total] at ht
  exact ht

/-- The dual-code inequality. Each right-hand term counts the codewords
entirely contained in the pair support of that occurrence. -/
theorem code_bound (K : Code d) (h : ∀ p, tally S p + 2*tally M p = 2)
    (hs : ∀ b ∈ S, support b ∈ K.words) :
    2 * total K.words factor ≤ total S (shortened K) + 2*total M (shortened K) := by
  have safe (c : Window d) (hc : tests K c ≠ 0) : total S (twoHit c) % 2 = 0 := by
    unfold tests at hc
    split at hc
    · next e =>
      have hz : total S (twoHit c) ≤ total S (fun _ => 0) := by
        apply total_le
        intro b hb
        have he : dot (support b) c = false := by
          simpa using List.all_eq_true.mp e _ (hs b hb)
        simp [twoHit,(residues b c).2.1 he]
      rw [total_const] at hz
      omega
    · contradiction
  have e := weighted_windows h (tests K) safe
  simp only [hit_count,test_count,total_scale] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from Nat.pow_pos (by decide))
  grind

private theorem factor_base : factor (empty d) = 2^d := by
  induction d with
  | zero => rfl
  | succ _ ih => simp [factor,empty,ih,Nat.pow_succ,Nat.mul_comm]

private theorem factor_pos (x : Mask d) : 1 ≤ factor x := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ _ ih =>
    have := ih x.2
    rw [factor]; split <;> omega

theorem weight_base (K : Code d) :
    2^d + K.words.length ≤ total K.words factor + 1 := by
  suffices aux : ∀ l : List (Mask d), empty d ∈ l → 2^d + l.length ≤ total l factor + 1 from
    aux _ K.base
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    simp only [List.length_cons,total_cons]
    rcases List.mem_cons.mp h with e | h
    · subst a
      have he := total_le l (fun _ => 1) factor (fun x _ => factor_pos x)
      rw [total_const] at he
      rw [factor_base]; omega
    · have := ih h
      have := factor_pos a
      omega

private theorem one_word (K : Code d) (x : Mask d) (f : Mask d → Nat)
    (h : ∀ y ∈ K.words, f y ≤ 1) (hw : ∀ y ∈ K.words, f y ≠ 0 → y=x) :
    total K.words f ≤ 1 := by
  have aux (l : List (Mask d)) (hn : l.Nodup)
      (hl : ∀ y ∈ l, f y ≤ 1) (he : ∀ y ∈ l, f y ≠ 0 → y=x) :
      total l f ≤ 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [total_cons]
      obtain ⟨ha,hh⟩ := List.nodup_cons.mp hn
      by_cases hz : f a = 0
      · rw [hz,Nat.zero_add]
        exact ih hh (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          (fun y hy => he y (List.mem_cons_of_mem _ hy))
      · have hx := he a List.mem_cons_self hz
        have gt : total l f ≤ total l (fun _ => 0) := by
          apply total_le
          intro y hy
          by_cases e : f y = 0
          · omega
          · have hyx := he y (List.mem_cons_of_mem _ hy) e
            exact (ha (hx.symm ▸ hyx ▸ hy)).elim
        rw [total_const] at gt
        have := hl a List.mem_cons_self
        omega
  exact aux _ K.unique h hw

/-- A support may be empty; otherwise its only two subwords belonging
to the code are itself and the zero word. -/
def Minimal (K : Code d) (b : Box d) : Prop :=
  ∀ x ∈ K.words, inside x (support b) = true → x=empty d ∨ x=support b

/-- No nonempty codeword is supported entirely on the mask. -/
def Avoids (K : Code d) (b : Box d) : Prop :=
  ∀ x ∈ K.words, inside x (support b) = true → x=empty d

theorem minimal_le (K : Code d) (b : Box d) (h : Minimal K b) : shortened K b ≤ 2 := by
  classical
  let f (x : Mask d) := if x=empty d then 1 else 0
  let g (x : Mask d) := if x=support b then 1 else 0
  have hh : shortened K b ≤ total K.words (fun x => f x + g x) := by
    apply total_le
    intro x hx
    split
    · next e =>
      rcases h _ hx e with he|he
      · simp [f,he]
      · simp [g,he]
    · omega
  rw [total_plus] at hh
  have hf := one_word K (empty d) f (by intros; unfold f; split <;> omega)
    (by intros; unfold f at *; split at * <;> simp_all)
  have hg := one_word K (support b) g (by intros; unfold g; split <;> omega)
    (by intros; unfold g at *; split at * <;> simp_all)
  omega

theorem avoids_le (K : Code d) (b : Box d) (h : Avoids K b) : shortened K b ≤ 1 := by
  apply one_word K (empty d)
  · intro x hx; split <;> omega
  · intro x hx; split
    · next e => exact fun _ => h _ hx e
    · simp

/-- Strict threshold for general weighted families. -/
theorem strict (K : Code d) (h : ∀ p, tally S p + 2*tally M p = 2)
    (hs : ∀ b ∈ S, support b ∈ K.words)
    (hm : ∀ b ∈ S, Minimal K b) (ha : ∀ b ∈ M, Avoids K b)
    (hne : S ≠ []) : 2^d < S.length + M.length := by
  have het := code_bound K h hs
  have heu := weight_base K
  have hem := total_le M (shortened K) (fun _ => 1) (fun b hb => avoids_le K b (ha b hb))
  rw [total_const] at hem
  by_cases ht : 2 ≤ K.words.length
  · have he := total_le S (shortened K) (fun _ => 2) (fun b hb => minimal_le K b (hm b hb))
    rw [total_const] at he
    omega
  · have he := total_le S (shortened K) (fun _ => K.words.length) (fun b _ => by
      have hz := total_le K.words (fun x => if inside x (support b) then 1 else 0)
        (fun _ => 1) (fun _ _ => by split <;> omega)
      simpa only [shortened,total_const,Nat.one_mul] using hz)
    rw [total_const] at he
    have hp := List.length_pos_of_mem K.base
    have := List.length_pos_iff.mpr hne
    rw [show K.words.length = 1 by omega] at he
    omega

/-- Double covers need no second list. -/
theorem double_strict (K : Code d) (h : Double S) (hs : ∀ b ∈ S, support b ∈ K.words)
    (hm : ∀ b ∈ S, Minimal K b) : 2^d < S.length := by
  have hc (p : Point d) : tally S p + 2*tally [] p = 2 := by rw [h p]; rfl
  have hn : S ≠ [] := by
    intro e
    have he := code_bound K hc hs
    have hw := weight_base K
    have hp := List.length_pos_of_mem K.base
    have := Nat.pow_pos (n:=d) (show 0 < 2 by decide)
    rw [e,total_nil] at he
    omega
  exact strict K hc hs hm (by simp) hn

end Ternary.SupportCode
