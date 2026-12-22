import Ternary.FlareRates

/-! Three-direction budget, including arbitrary residual ordinary boxes. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 2200000
variable {d : Nat} {A S M B N : List (Box (d+3))}

private theorem account (A : List (Box (d+3))) :
    tri (fun i => (face i A).length) + debit A = 2*A.length := by
  have a := priceFace A (fun _ => 1)
  simp only [total_const,Nat.one_mul,Nat.mul_one] at a
  rw [a,debit,←total_plus,←total_const]
  apply congrArg (total A);funext b
  have h : size b.1 ≤ 2 := by
    cases b.1 with
    | one t | omitOne t => revert t;decide
  unfold first;omega

theorem singleBudget (lo : Floor (d+2)) (h : Mixed B N) :
    3*2^(d+2) + debit B + debit N ≤ 2*(B.length+N.length) := by
  have e (i : I) : Mixed (face i B) (face i N) := by
    intro t;rw [faceMass,faceMass];exact h _
  have a (i) := lo _ _ (e i)
  have u := account B;have v := account N
  have := a 0;have := a 1;have := a 2
  simp only [tri] at u v;omega

theorem alphaBudget (lo : Floor (d+2)) (h : Mixed B N) :
    36*2^d + alpha B + alpha N ≤ 6*(B.length+N.length) := by
  have e (N : List (Box (d+3))) : alpha N = debit N + debit (N.map shift) + debit ((N.map shift).map shift) := by
    unfold alpha debit
    clear h
    induction N with
    | nil => rfl
    | cons b N ih =>
      rw [List.map_cons,List.map_cons,total_cons,total_cons,total_cons,total_cons]
      rw [ih]
      unfold singles first second third shift
      dsimp only
      ac_rfl
  rw [e B,e N]
  have a := singleBudget lo h
  have b := singleBudget lo (rotate h)
  have c := singleBudget lo (rotate (rotate h))
  simp only [List.length_map,Nat.pow_add] at a b c
  omega


def slack (A S M : List (Box (d+3))) :=
  6*((A++S).length+M.length) - (36*2^d + alpha S + alpha M)

theorem pay (h : Mixed (A++S) M) (p : Pairs A)
    (e : 6*2^d + 3*(DawnMix.cost S + tailBill S) ≤ 2*A.length + 6*free M + 6*S.length) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := (global h p).1;have := counts M
  rw [Nat.pow_add,List.length_append];omega

theorem shrink (lo : Floor (d+2)) (h : Mixed (A++S) M) (p : Pairs A) :
    234*2^d + 6*free M + 4*slack A S M + 6*S.length + 4*alpha S ≤
      30*((A++S).length+M.length) + 9*DawnMix.cost S + 3*tailBill S + 2*sideBill S := by
  have a := (global h p).2
  have f := counts M
  have b := alphaBudget lo h
  have e : alpha (A++S) = alpha A + alpha S := by
    simp [alpha,total]
  rw [e] at b
  unfold slack;rw [List.length_append] at *
  omega

theorem simultaneous (lo : Floor (d+2)) (h : Mixed (A++S) M) (p : Pairs A)
    {g : Nat} (u : (A++S).length+M.length+g=2^(d+3)) :
    2*A.length + 6*free M + 6*g + 6*S.length ≤ 6*2^d + 3*(DawnMix.cost S + tailBill S) ∧
    30*g + 6*free M + 4*slack A S M + 6*S.length + 4*alpha S ≤
       6*2^d + 9*DawnMix.cost S + 3*tailBill S + 2*sideBill S := by
  have := shrink lo h p;have := (global h p).1;have := counts M
  rw [Nat.pow_add] at u;rw [List.length_append] at *;omega

def widths (S : List (Box (d+3))) := total S fun r => pairs (tail r)

theorem pointRates (q : Points S) :
    tailBill S = widths S ∧ sideBill S = 3*widths S ∧ alpha S = 3*S.length := by
  induction S with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r L ih =>
    have z := ih (fun c m => q c (List.mem_cons_of_mem r m))
    obtain ⟨i,j,k⟩ := q r List.mem_cons_self
    simp only [tailBill,sideBill,tariff,widths,alpha,total_cons,List.length_cons,cheap,
      singles,first,second,third,i,j,k] at z ⊢
    simp;omega

theorem shared (h : Mixed (A++S) M) (p : Pairs A) (q : Points S)
    (t : 6*2^d + 3*widths S ≤ 2*A.length + 6*free M + 3*S.length) :
    2^(d+3) ≤ (A++S).length + M.length := by
  apply pay h p
  rw [pointPrice q,(pointRates q).1];omega

theorem ninetySeven (lo : Floor (d+2)) (h : Mixed (A++S) M) (p : Pairs A) (q : Points S)
    (t : widths S ≤ S.length) :
    39*2^d + free M ≤ 5*((A++S).length + M.length) := by
  have v := shrink lo h p
  obtain ⟨i,j,k⟩ := pointRates q
  rw [pointPrice q,i,j,k] at v
  omega

theorem fallback (lo : Floor (d+2)) (h : Mixed (A++S) M) (p : Pairs A) (q : Points S)
    (u : 6*2^d + 9*widths S ≤ 9*S.length + 6*free M + 4*slack A S M) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have v := shrink lo h p
  obtain ⟨i,j,k⟩ := pointRates q
  rw [pointPrice q,i,j,k] at v
  rw [Nat.pow_add];omega

end Ternary.FlareAtom
