import Ternary.SupportSpan
import Ternary.Layers

/-! A code need not contain all the supports. Apply its character sum
to the local 3:2 cost inequality, retaining the correction from
two-point traces. The expression stays in natural numbers. -/
namespace Ternary.SupportCode
open Lower Chart
variable {d : Nat} {S M : List (Box d)}

private theorem raw (b : Box d) :
    census 1 1 (fun c => cost (vol c b)) = 2^d * (3+pairs b) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    cases h : b.1 with
    | one v =>
      rw [census_one 1 1 b v h cost rfl, ih]
      simp only [pairs,h,Nat.pow_succ]
      grind
    | omitOne v =>
      rw [census_pair 1 1 b v h cost rfl, ih]
      have e := odd_count b.2
      unfold oddHit at e
      simp only [cost_double,census_mul,e,pairs,h,Nat.pow_succ]
      grind

private def fee (x : Mask d) (b : Box d) (c : Window d) := plus x c * cost (vol c b)

private def headFee (x : Mask (d+1)) (b : Box (d+1)) (c : Window d) :=
  1*fee x b (none,c) + 1*(fee x b (some 0,c) + fee x b (some 1,c) + fee x b (some 2,c))

private theorem one (x : Mask (d+1)) (b : Box (d+1)) {v}
    (hb : b.1 = .one v) (c : Window d) :
    headFee x b c = if x.1 then 2*cost (vol c b.2) else 2*fee x.2 b.2 c := by
  have hz : cost 0 = 0 := rfl
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    cases hx : x.1 <;> cases hd : dot x.2 c <;>
    simp [headFee,fee,plus,dot,vol,hb,hx,hd,overlap,Side.hit,hz] <;> omega

private theorem pair (x : Mask (d+1)) (b : Box (d+1)) {v}
    (hb : b.1 = .omitOne v) (c : Window d) :
    headFee x b c + (if x.1 then 2*mark x.2 b.2 c else 0) =
    2*fee x.2 b.2 c + (if x.1 then 4*oddHit c b.2 else 2*mark x.2 b.2 c) := by
  have hz : cost 0 = 0 := rfl
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    cases hx : x.1 <;> cases hd : dot x.2 c <;>
    simp [headFee,fee,mark,oddHit,plus,dot,vol,hb,hx,hd,overlap,Side.hit,hz,cost_double] <;> omega

private theorem fee_total (x : Mask d) (b : Box d) :
    census 1 1 (fee x b) + 2^d * (2*wt x * (if inside x (support b) then 1 else 0)) =
      2^d * (3+pairs b) * (1 + (if inside x (support b) then 1 else 0)) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have ht := ih x.2 b.2
    change census 1 1 (headFee x b) + _ = _
    cases hb : b.1 with
    | one v =>
      rw [funext (one x b hb)]
      cases hx : x.1 <;>
        simp [hx, raw, census_mul, inside, support, hb, pairBit, wt,
          pairs, Nat.pow_succ] <;> grind
    | omitOne v =>
      have e := congrArg (census 1 1) (funext (pair x b hb))
      cases hx : x.1 <;>
        simp [hx, census_add, census_mul, odd_count, mark_count, inside, support, hb, pairBit,
          wt, pairs,Nat.pow_succ] at e ⊢ <;> grind

/-- Twice the sum of the Hamming weights of codewords supported on this box. -/
def rebate (K : Code d) (b : Box d) :=
  total K.words (fun x => 2*wt x * (if inside x (support b) then 1 else 0))

def bill (K : Code d) (b : Box d) :=
  census 1 1 (fun c => tests K c * cost (vol c b))

theorem bill_exact (K : Code d) (b : Box d) :
    bill K b + 2^d * rebate K b = 2^d * ((3+pairs b)*shortened K b) := by
  have e := congrArg (total K.words) (funext (fun x => fee_total x b))
  have h := exchange K (fun c => cost (vol c b))
  rw [raw] at h
  change total K.words (fun x => census 1 1 (fee x b)) = _ + bill K b at h
  rw [total_plus,h,total_scale,total_scale,total_plus,total_const] at e
  unfold rebate shortened
  grind

private theorem charge (h : ∀ p, tally S p + 2*tally M p = 2) (c : Window d) :
    6 ≤ total S (fun b => cost (vol c b)) + 6*total M (oddHit c) := by
  have hv (w : Window d) : (total S (vol w) + 2*total M (vol w)) % 4 = 2 := by
    rw [← mass_tally, ← mass_tally, ← mass_mul, ← mass_add,
      show (fun p => tally S p + 2*tally M p) = (fun _ => 2) from funext h]
    exact mass_two w
  by_cases hz : total M (oddHit c) = 0
  · have := hv c
    have := reduce M c
    rw [hz,Nat.mul_zero,Nat.add_zero]
    refine Lower.local_bound S (vol c) (by omega) ?_
    intro b hb
    obtain ⟨w,hw,he⟩ := slice c b hb
    have := hv w
    exact ⟨_,hw,he,by omega⟩
  · omega

/-- The strengthened shortening inequality allows an arbitrary code;
not even the principal supports have to be codewords. -/
theorem mixed_bound (K : Code d) (h : ∀ p, tally S p + 2*tally M p = 2) :
    6 * total K.words factor + total S (rebate K) ≤
      total S (fun b => (3+pairs b)*shortened K b) + 6*total M (shortened K) := by
  have ha (c : Window d) :
      6 * tests K c ≤ total S (fun b => tests K c * cost (vol c b)) +
        6 * total M (fun b => tests K c * oddHit c b) := by
    rw [total_scale,total_scale]
    have := Nat.mul_le_mul_left (tests K c) (charge h c)
    grind
  have he := census_mono 1 1 ha
  rw [census_mul,test_count,census_add,census_mul,census_total,census_total] at he
  simp only [hit_count,total_scale] at he
  change _ ≤ total S (bill K) + _ at he
  have hr := congrArg (total S) (funext (fun b => bill_exact K b))
  rw [total_plus,total_scale,total_scale] at hr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from Nat.pow_pos (by decide))
  grind

private theorem support_inside (x : Mask d) : inside x x = true := by
  induction d with
  | zero => rfl
  | succ n ih => cases hx : x.1 <;> simp [inside,hx,ih]

theorem wt_support (b : Box d) : wt (support b) = pairs b := by
  induction d with
  | zero => rfl
  | succ n ih => cases e : b.1 <;> simp [wt,support,pairs,pairBit,e,ih,Nat.add_comm]

private theorem contributes {α : Type} {l : List α} {x : α} (f : α → Nat) (h : x ∈ l) :
    f x ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

private theorem minimal_bill (K : Code d) (b : Box d)
    (hc : support b ∈ K.words) (hm : Minimal K b) :
    (3+pairs b)*shortened K b ≤ 6+rebate K b := by
  have he := contributes (fun x => 2*wt x*(if inside x (support b) then 1 else 0)) hc
  simp only [support_inside,wt_support,ite_true,Nat.mul_one] at he
  have := Nat.mul_le_mul_left (3+pairs b) (minimal_le K b hm)
  unfold rebate
  omega

private theorem small_bill (K : Code d) (b : Box d) (h : Avoids K b) :
    (3+pairs b)*shortened K b ≤ 3+pairs b := by
  simpa using Nat.mul_le_mul_left (3+pairs b) (avoids_le K b h)

private theorem low_rank (h : Double S) : ∃ b ∈ S, pairs b ≤ 1 := by
  apply Classical.byContradiction
  intro hn
  have e (l : List (Box d)) (hl : ∀ b ∈ l, 2 ≤ pairs b) :
      total l (fun b => 2^pairs b) % 4 = 0 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (hl b List.mem_cons_self)
      rw [total_cons,hu,Nat.pow_add]
      omega
  have he := e S (fun b hb => Nat.le_of_not_gt (fun t => hn ⟨b,hb,by omega⟩))
  rw [volume h] at he
  have odd (n : Nat) : 3^n % 2 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have := odd d
  omega

private theorem strict_sum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ b ∈ l, f b ≤ g b) {a : α} (ha : a ∈ l) (e : f a < g a) :
    total l f < total l g := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [total_cons,total_cons]
    have hl (c) (hc : c ∈ l) := h c (List.mem_cons_of_mem _ hc)
    have hb := h b List.mem_cons_self
    rcases List.mem_cons.mp ha with rfl|ha
    · have := total_le l f g hl; omega
    · have := ih hl ha; omega

/-- Small supports need not be codewords, and can span the entire cube.
Only the supports with four or more pair sides must be minimal words. -/
theorem mixed_strict (K : Code d) (h : Double S)
    (hs : ∀ b ∈ S, pairs b ≤ 3 → Avoids K b)
    (hl : ∀ b ∈ S, 4 ≤ pairs b → support b ∈ K.words ∧ Minimal K b) :
    2^d < S.length := by
  have hc (p : Point d) : tally S p + 2*tally [] p = 2 := by rw [h p]; rfl
  have he := mixed_bound K hc
  have H (b) (hb : b ∈ S) : (3+pairs b)*shortened K b ≤ 6+rebate K b := by
    by_cases e : pairs b ≤ 3
    · have := small_bill K b (hs b hb e); omega
    · obtain ⟨x,y⟩ := hl b hb (by omega)
      exact minimal_bill K b x y
  obtain ⟨b,hb,hp⟩ := low_rank h
  have hlt : (3+pairs b)*shortened K b < 6 + rebate K b := by
    have := small_bill K b (hs b hb (by omega))
    omega
  have hr := strict_sum (f:=fun b => (3+pairs b)*shortened K b)
    (g:=fun b => 6+rebate K b) H hb hlt
  rw [total_plus,total_const] at hr
  rw [total_nil] at he
  have := weight_base K
  have := List.length_pos_of_mem K.base
  omega

private theorem wt_sub {x y : Mask d} (h : inside x y = true) : wt x ≤ wt y := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [inside,Bool.and_eq_true] at h
    have := ih h.2
    cases hx : x.1 <;> cases hy : y.1 <;> simp [wt,hx,hy] at h ⊢ <;> omega

def largeCode (L : List (Box d)) := generated (L.filter fun b => decide (4 ≤ pairs b))

/-- Generate the code only on boxes having at least four pair sides.
Distance at least four then takes care of *all* other supports. -/
theorem large_strict (h : Double S)
    (hd : ∀ x ∈ (largeCode S).words, x ≠ empty d → 4 ≤ wt x)
    (hm : ∀ b ∈ S, 4 ≤ pairs b → Minimal (largeCode S) b) : 2^d < S.length := by
  apply mixed_strict (largeCode S) h
  · intro b _ hb x hx hi
    have hle := wt_sub hi
    rw [wt_support] at hle
    exact Classical.byContradiction (fun e => by have := hd x hx e; omega)
  · intro b hb hx
    refine ⟨?_,hm b hb hx⟩
    exact support_mem _ (List.mem_filter.mpr ⟨hb,decide_eq_true hx⟩)

end Ternary.SupportCode
