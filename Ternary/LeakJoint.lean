import Ternary.LeakGrid

/-! Joint activity when selected directions may interact. Only an
otherwise clean hole lacking every compatible pair needs a penalty. -/
namespace Ternary.Active.Refine.Cascade.Leak
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

def Agrees (L : List (Box d)) (A B : Fin d → Prop) (x : Window d) :=
  ∃ i j, First L A i x ∧ First L B j x ∧ Compatible L A B i j x

noncomputable def miss (L : List (Box d)) (A B : Fin d → Prop) (x : Window d) :=
  if count L x = 0 ∧ dirtyCount L A x = 0 ∧ dirtyCount L B x = 0 ∧
    ¬Agrees L A B x then 1 else 0

private theorem get_first (a : active L A x = 1) : ∃ i, First L A i x := by
  unfold active at a
  split at a
  · next u => exact locate u
  contradiction

private theorem clear_row (cov : Double L) (a : First L A i x) (z : count L x = 0)
    (o : dirtyCount L A x = 0) (v : Cut) : count L (put x i v) ≤ 2 := by
  have b : count L (put x i v) % 4 + 2*carry L (put x i v) = 2 := carry_formula cov _
  by_cases p : 4 ≤ count L (put x i v)
  · have m := sumI_ge (fun j => if Dirty L A j x then 1 else 0) i
    rw [ite_eq_left (show Dirty L A i x from ⟨a,z,v,p⟩)] at m
    exact False.elim (Nat.not_le_of_lt (show dirtyCount L A x < 1 by omega) m)
  omega

theorem quiet_zero (safe : QuietCut L A) (sub : ∀ j, B j → ¬A j)
    (a : active L A x = 1) (b : active L B x = 1) :
    miss L A B x = 0 := by
  obtain ⟨i,p⟩ := get_first a
  obtain ⟨j,q⟩ := get_first b
  exact ite_eq_right fun e => e.2.2.2 ⟨i,j,p,q,of_quiet_cut safe sub p q⟩

theorem crossing (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K) :
    6*subtotal K (emptyAt L) ≤ 55*subtotal K (high L) + 6*subtotal K (miss L A B) := by
  have t (x) : K x * emptyAt L x ≤ K x * dirtyCount L A x + K x * dirtyCount L B x +
      K x * pairsAt L A B x + K x * miss L A B x := by
    by_cases no : K x = 0
    · simp [no]
    rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    by_cases z : count L x = 0
    · simp only [emptyAt,z,ite_true]
      by_cases c : dirtyCount L A x = 0
      · by_cases e : dirtyCount L B x = 0
        · by_cases hit : Agrees L A B x
          case neg => simp [miss,z,c,e,hit]
          obtain ⟨i,j,a,b,ok⟩ := hit
          have g : Clean L i j x := ⟨z,a.2.1,b.2.1,clear_row cov a z c,clear_row cov b z e⟩
          let f := stamp L A B (Admissible L A B)
          have m := Nat.le_trans (sumI_ge (fun j => f i j x) j)
            (sumI_ge (fun i => sumI (fun j => f i j x)) i)
          have p : f i j x = 1 := ite_eq_left ⟨a,b,g,ok⟩
          change f i j x ≤ pairsAt L A B x at m
          omega
        omega
      omega
    simp [emptyAt,z]
  have q := census_mono 1 1 t
  rw [census_add,census_add,census_add] at q
  change subtotal K (emptyAt L) ≤ subtotal K (dirtyCount L A) + subtotal K (dirtyCount L B) +
    subtotal K (pairsAt L A B) + subtotal K (miss L A B) at q
  have p : 2*subtotal K (dirtyCount L A) ≤ 5*subtotal K (high L) := dirty cov wa K sa
  have r : 2*subtotal K (dirtyCount L B) ≤ 5*subtotal K (high L) := dirty cov wb K sb
  have := budget cov wa wb sub sa sb
  omega

/-- Each missing hole costs 132 in the units of this inequality. -/
theorem joint (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K)
    (onA : ∀ x, K x ≠ 0 → active L A x = 1) :
    622*census 1 1 K ≤ 605*subtotal K (count L) + 132*subtotal K (miss L A B) := by
  have q := crossing cov wa wb sub sa sb
  have z := ratio_five cov wa K onA (fun _ _ p => sa _ _ p.1)
  have vol : census 1 1 K = subtotal K (emptyAt L) + subtotal K (occupied L) := by
    unfold subtotal; rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold emptyAt occupied; split <;> simp
  have r : 2 * subtotal K (occupied L) + 2 * subtotal K (high L) ≤ subtotal K (count L) := by
    unfold subtotal; rw [←census_mul,←census_mul,←census_add]
    apply census_mono
    intro x
    rw [Nat.mul_left_comm 2,Nat.mul_left_comm 2 (K x) (high L x),←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have e : count L x % 4 + 2 * carry L x = 2 := carry_formula cov _
    unfold high occupied; split <;> split <;> omega
  omega

end Ternary.Active.Refine.Cascade.Leak
