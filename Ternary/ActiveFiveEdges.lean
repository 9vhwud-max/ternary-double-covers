import Ternary.ActiveFiveStep
import Ternary.JointParity

/-! A blank-axis condition for modular covers in dimension eight. -/
namespace Ternary.Active.Modular
open Lower Chart Joint

variable {d : Nat}
private def fullWindow : (n : Nat) → Window n
  | 0 => ()
  | n+1 => (none, fullWindow n)


private theorem even {L : List (Box d)} (h : Modular L) : C L 0 % 2 = 0 := by
  have hu := even_units h (fullWindow d)
  have single (b : Box d) : vol (fullWindow d) b = 1 ↔ pairs b = 0 := by
    clear hu h L
    induction d with
    | zero => simp [vol,pairs]
    | succ n ih =>
      have ho : overlap none b.1 = isPair b.1 + 1 := by
        cases b.1 with
        | one x | omitOne x => revert x; decide
      rw [vol,fullWindow]
      change overlap none b.1 * vol (fullWindow n) b.2 = 1 ↔ _
      rw [ho]
      cases hb : b.1 <;> simp [isPair,pairs,hb,ih] <;> omega
  have he : ∀ l : List (Box d), (units l (fullWindow d)).length = C l 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      by_cases e : pairs b = 0 <;> simp [units,C,single,e, Nat.add_comm] at ih ⊢ <;> exact ih
  rw [he] at hu
  exact hu

private theorem three {L : List (Box 7)} (h : Modular L) (hx : C L 0 = 0) :
    3 ≤ C L 1 := by
  let F := fun t : Nat => if t=7 then 1 else 0
  have hg : ∀ k : Fin 8, budget 7 F k.val =
      25200*(if k.val=0 then 1 else 0) + 16800*(if k.val=1 then 1 else 0) := by
    unfold F; decide +kernel
  have he (b : Box 7) : budget 7 F (pairs b) =
      25200*(if pairs b=0 then 1 else 0) + 16800*(if pairs b=1 then 1 else 0) :=
    hg ⟨_,Nat.lt_succ_of_le (pairs_le b)⟩
  have hw : allWeight 7 (fun t => 50400*F t) 0 = 50400 := by unfold F; decide +kernel
  have hs := layer F h
  unfold budget at he
  simp only [he,total_plus,total_scale,hw] at hs
  change 50400 ≤ 25200*C L 0 + 16800*C L 1 at hs
  omega

private def doubles (L : List (Box d)) (i : Fin d) :=
  total L (fun b => if pairs b = 2 then isPair (axis b i) else 0)

private theorem total_doubles (L : List (Box d)) : sumI (doubles L) = 2*C L 2 := by
  unfold doubles C
  rw [sumI_swap,←total_scale]
  apply congrArg (total L)
  funext b
  by_cases hb : pairs b = 2
  · simp only [hb,ite_true,sumI_pairs,Nat.mul_one]
  · simp [hb,sumI_zero]

private theorem row_le (L : List (Box 8)) (i : Fin 8) :
    sum3 (fun v => C (restrictList L i v) 1) ≤ C L 1 + 2*doubles L i := by
  simp only [C,doubles,sum3,restrict_total,←total_scale,←total_plus,←Nat.add_mul,side_mass]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> grind

theorem blank {L : List (Box 8)} (h : Modular L) (h0 : C L 0 = 0) (h1 : C L 1 = 7) :
    C L 2 ≠ 1 := by
  have each (i : Fin 8) : 2 ≤ Xi L i + 2*doubles L i := by
    apply Nat.le_of_not_gt
    intro small
    have hi (v : Fin 3) : C (restrictList L i v) 0 = 0 := by
      have := even (restrict h i v)
      have := one_cut L i v
      omega
    have hs (v : Fin 3) := three (restrict h i v) (hi v)
    have := hs 0; have := hs 1; have := hs 2
    have he := row_le L i
    simp only [sum3] at he; omega
  have ht := sumI_mono each
  rw [sumI_add,sum_Xi,sumI_mul,total_doubles] at ht
  change 16 ≤ C L 1 + 2*(2*C L 2) at ht
  omega

end Ternary.Active.Modular
