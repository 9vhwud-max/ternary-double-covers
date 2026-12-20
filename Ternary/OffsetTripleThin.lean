import Ternary.OffsetTripleMarks

/-! The all-star window forces at least eight units of thin cost. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)}

private def apex : (n : Nat) → Window n
  | 0 => ()
  | n+1 => (none,apex n)

private theorem apex_axis (i : Fin d) : axis (apex d) i = none := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

private theorem apex_vol (b : Box d) : vol (apex d) b = 2^pairs b := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change overlap none b.1 * vol (apex n) b.2 = _
    have ho : overlap none b.1 = isPair b.1 + 1 := by
      cases b.1 with
      | one x | omitOne x => revert x; decide
    rw [ho,ih]
    cases hb : b.1 <;> simp [isPair,pairs,hb,Nat.pow_succ,Nat.mul_comm]

private theorem apex_line (i : Fin d) (b : Box d) :
    3*allAt i (fun x => oddHit x b) (apex d) ≤ 2*thinFee b := by
  obtain ⟨n,e⟩ := factor (apex d) b i
  have id := e (axis (apex d) i)
  rw [put_back,apex_axis,apex_vol] at id
  have z : 2 ≤ pairs b → n%2 = 0 := by
    intro t
    rw [show pairs b = 2 + (pairs b-2) by omega,Nat.pow_add,show 2^2=4 by decide] at id
    have ho : overlap none (axis b i) = 1 ∨ overlap none (axis b i) = 2 := by
      cases axis b i with
      | one v | omitOne v => revert v; decide
    rcases ho with y|y <;> rw [y] at id <;> omega
  have s : allAt i (fun x => oddHit x b) (apex d) = 2*(n%2) := by
    cases y : axis b i with
    | omitOne v | one v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        simp [allAt,sum4,sum3,oddHit,e,y,overlap,Side.hit] <;> omega
  rw [s]; unfold thinFee; split <;> (try split) <;> omega

theorem fee_min (h : Double L) : 8 ≤ total L thinFee := by
  by_cases z : count L (apex d) = 0
  · obtain ⟨i,hi⟩ := live_at h z
    have key (M : List (Box d)) : 3*allAt i (count M) (apex d) ≤ 2*total M thinFee := by
      induction M with
      | nil => exact Nat.le_refl _
      | cons b M ih =>
        have := apex_line i b
        simp only [count,allAt,sum4,sum3,total_cons] at ih this ⊢
        omega
    have := key L
    have := odd_line_mass h (apex d) i hi.1.1
    omega
  have s : 4*count L (apex d) ≤ total L thinFee := by
    unfold count; rw [← total_scale]
    apply total_le; intro b _
    rw [oddHit,apex_vol]
    by_cases y : pairs b = 0
    · simp [thinFee,y]
    rw [show pairs b = (pairs b-1)+1 by omega,Nat.pow_succ]
    omega
  have u : count L (apex d)%4 + 2*carry L (apex d) = 2 := carry_formula h _
  omega

theorem marked_price (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) :
    1920*2^d + 16*total L thinFee < total C q + 1920*L.length := by
  have b (T : List (Box d)) : 32*(q T * credit 5 T) ≤ 2^d*q T := by
    rw [Nat.mul_left_comm,Nat.mul_comm (2^d)]
    exact Nat.mul_le_mul_left _ (credit_bound 5 T)
  have u := total_le C _ _ (fun T _ => b T)
  rw [total_scale,total_scale] at u
  have := cap h w C q full
  have := all_marks h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm _ 1920,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 1920,Nat.mul_left_comm _ 16]
  omega

theorem marked_scarcity (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ T i, Invoice L T i → T ∈ C) :
    192*2^d + 13 ≤ C.length + 192*L.length := by
  have b := marked_price h w C (fun _ => 10)
    (fun T i e => ⟨full T i e, Nat.min_le_left _ _⟩)
  have := fee_min h
  rw [total_const] at b; omega

theorem marked_cheap (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) (price : total C q ≤ 2048) :
    2^d ≤ L.length := by
  have := marked_price h w C q full
  have := fee_min h
  omega

theorem marked_few (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ T i, Invoice L T i → T ∈ C) (size : C.length ≤ 204) :
    2^d ≤ L.length := by
  have := marked_scarcity h w C full; omega

end Ternary.Active.Refine.Foot.Offset
