import Ternary.Flip
import Ternary.SupportCode

/-!
# The carry on the four-letter grid of windows

A pair on axis i contributes the projection of the box to a parity
field.  It is the parity of these fields, only on the free axes,
that determines the number of odd traces modulo four.
-/
namespace Ternary.Active
open Lower Chart SupportCode
variable {d : Nat}

/-- Product of the other overlaps, restricted to boxes paired on i. -/
def markAt : {n : Nat} → Window n → Box n → Fin n → Nat
  | 0, _, _ => Fin.elim0
  | _+1, c, b => Fin.cases (motive := fun _ => Nat)
      (isPair b.1 * vol c.2 b.2)
      (fun i => overlap c.1 b.1 * markAt c.2 b.2 i)

/-- Number of projected hits (with their trace multiplicities). -/
def field (L : List (Box d)) (i : Fin d) (c : Window d) :=
  total L (fun b => markAt c b i)

def inactive (L : List (Box d)) (i : Fin d) : Prop :=
  ∀ c, field L i c % 2 = 0

def term (L : List (Box d)) (c : Window d) (i : Fin d) :=
  if axis c i = none then field L i c else 0

def carry (L : List (Box d)) (c : Window d) :=
  sumI (term L c) % 2

private def raw (c : Window d) (b : Box d) :=
  sumI (fun i => if axis c i = none then markAt c b i else 0)

private theorem raw_head (c : Window (d+1)) (b : Box (d+1)) :
    raw c b = (if c.1 = none then isPair b.1 * vol c.2 b.2 else 0) +
      overlap c.1 b.1 * raw c.2 b.2 := by
  unfold raw
  rw [sumI, ← sumI_mul]
  congr 1
  apply congrArg sumI; funext i
  simp only [axis,markAt,Fin.cases_succ]
  by_cases h : axis c.2 i = none <;> simp [h]

private theorem mod_product (c : Window d) (b : Box d) :
    vol c b % 4 = (oddHit c b + 2*raw c b) % 4 := by
  unfold oddHit
  induction d with
  | zero => rfl
  | succ n ih =>
    have := ih c.2 b.2
    rw [raw_head,vol]
    cases hc : c.1 with
    | none =>
      have e : overlap none b.1 = 1 + isPair b.1 := by
        cases b.1 with
        | one v | omitOne v => revert v; decide
      rw [e]
      cases b.1 <;> simp [isPair] <;> omega
    | some v =>
      have ho : overlap (some v) b.1 = 0 ∨ overlap (some v) b.1 = 1 := by
        cases b.1 <;> simp [overlap,Side.hit] <;> grind
      rcases ho with e|e <;> simp [e,this]

theorem sum_raw (L : List (Box d)) (c : Window d) :
    sumI (term L c) = total L (raw c) := by
  unfold raw
  rw [← sumI_swap]
  apply congrArg sumI; funext i
  by_cases h : axis c i = none <;> simp [term,h,field,total_const]

private theorem mod_list (L : List (Box d)) (c : Window d) :
    total L (vol c) % 4 = (total L (oddHit c) + 2*total L (raw c)) % 4 := by
  induction L with
  | nil => rfl
  | cons b l ih => simp only [total_cons]; have := mod_product c b; omega

theorem carry_formula {L : List (Box d)} (h : Double L) (c : Window d) :
    total L (oddHit c) % 4 + 2*carry L c = 2 := by
  rw [carry,sum_raw]
  have := mod_list L c
  have := double_mod h c
  omega

theorem carry_bound {L : List (Box d)} (h : Double L) :
    2 * 4^d ≤ 2^d * L.length + 2*census 1 1 (carry L) := by
  have ht := census_mono 1 1 (fun c => show 2 ≤ total L (oddHit c) + 2*carry L c by
    have := carry_formula h c; omega)
  rw [census_const,census_add,census_mul,census_total 1 1 L oddHit] at ht
  simp only [odd_count,total_const] at ht
  exact ht

private theorem put_zero (c : Window (d+1)) (u : Cut) : put c 0 u = (u,c.2) := rfl
private theorem put_next (c : Window (d+1)) (i : Fin d) (u : Cut) :
    put c i.succ u = (c.1,put c.2 i u) := rfl

private theorem vol_line (c : Window d) (b : Box d) (i : Fin d) :
    vol (put c i none) b = sum3 (fun v => vol (put c i (some v)) b) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [put_zero,vol,sum3,overlap,Nat.add_mul]
    | succ i => simp only [put_next,vol,ih,sum3,Nat.mul_add]

private theorem mark_line (c : Window d) (b : Box d) (i j : Fin d) (hne : i ≠ j) :
    markAt (put c j none) b i = sum3 (fun v => markAt (put c j (some v)) b i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simp only [put_next,markAt,Fin.cases_zero,vol_line,sum3,Nat.mul_add]
    · simp only [put_zero,markAt,Fin.cases_succ,sum3,overlap,Nat.add_mul]
    · rename_i a b'
      simp only [put_next,markAt,Fin.cases_succ,ih _ _ a b' (by intro e; subst a; contradiction),
        sum3,Nat.mul_add]

theorem field_line (L : List (Box d)) (c : Window d) (i j : Fin d) (hne : i ≠ j) :
    field L i (put c j none) = sum3 (fun v => field L i (put c j (some v))) := by
  simp only [field,mark_line _ _ i j hne,sum3,total_plus]

end Ternary.Active
