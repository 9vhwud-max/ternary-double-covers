import Ternary.CrossGrid
import Ternary.CrossPlane
import Ternary.OuterDirty

/-! Joint pricing on simultaneous activity. An exceptional heavy
vertex is counted at most five times per side, or twenty-five
times for a transverse pair. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

abbrev Width (L : List (Box d)) (A : Fin d → Prop) (s : Nat) :=
  ∀ i, A i → sumI (band L A i) ≤ s

noncomputable def cleanPairs (L : List (Box d)) (A B : Fin d → Prop) (x : Window d) :=
  sumI (fun i => sumI (fun j => stamp L A B (Clean L) i j x))

private theorem commute (K : Window d → Nat) (F : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => F i x)) = sumI (fun i => subtotal K (F i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * F i c)

theorem pair_budget (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (safe : QuietCut L A) (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K) :
    6*subtotal K (cleanPairs L A B) ≤ 25*subtotal K (high L) := by
  let m := stamp L A B (Clean L)
  let r (i j) (x : Window d) := headBit L A i x * (headBit L B j x * high L x)
  have p (i j) : 6*subtotal K (m i j) ≤ subtotal K (r i j) :=
    pair_weight safe sub sa sb (Clean L) (fun a b c =>
      ⟨fun _ _ => cross_unique cov safe a b c, cross_high cov safe a b c⟩) i j
  have t (i) : 6*subtotal K (fun x => sumI (fun j => m i j x)) ≤
      subtotal K (fun x => sumI (fun j => r i j x)) := by
    rw [commute K (m i),commute K (r i)]
    simpa only [sumI_mul] using sumI_mono (p i)
  have u := sumI_mono t
  rw [sumI_mul,←commute K (fun i x => sumI (fun j => m i j x)),
    ←commute K (fun i x => sumI (fun j => r i j x))] at u
  apply Nat.le_trans u
  unfold subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  rw [Nat.mul_left_comm 25]
  apply Nat.mul_le_mul_left
  have b : sumI (fun j => headBit L B j x * high L x) ≤ 5*high L x := by
    simp only [Nat.mul_comm _ (high L x),sumI_mul]
    exact Nat.mul_le_mul_left _ (first_bound wb x)
  simp only [r,sumI_mul]
  have a := Nat.mul_le_mul_right (sumI (fun j => headBit L B j x * high L x)) (first_bound wa x)
  simp only [Nat.mul_comm (headBit L A _ x),sumI_mul]
  rw [Nat.mul_comm]
  exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left 5 b) (by omega))

noncomputable def dirtyCount (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  sumI (fun i => if Dirty L A i x then 1 else 0)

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

theorem crossing (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (safe : QuietCut L A) (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K)
    (onA : ∀ x, K x ≠ 0 → active L A x = 1)
    (onB : ∀ x, K x ≠ 0 → active L B x = 1) :
    6*subtotal K (emptyAt L) ≤ 55*subtotal K (high L) := by
  have t (x) : K x * emptyAt L x ≤ K x * dirtyCount L A x + K x * dirtyCount L B x +
      K x * cleanPairs L A B x := by
    by_cases no : K x = 0
    · simp [no]
    rw [←Nat.mul_add,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    by_cases z : count L x = 0
    · simp only [emptyAt,z,ite_true]
      by_cases c : dirtyCount L A x = 0
      · by_cases e : dirtyCount L B x = 0
        · obtain ⟨i,a⟩ := get_first (onA x no)
          obtain ⟨j,b⟩ := get_first (onB x no)
          have g : Clean L i j x := ⟨z,a.2.1,b.2.1,clear_row cov a z c,clear_row cov b z e⟩
          let f := stamp L A B (Clean L)
          have m := Nat.le_trans (sumI_ge (fun j => f i j x) j)
            (sumI_ge (fun i => sumI (fun j => f i j x)) i)
          have p : f i j x = 1 := ite_eq_left ⟨a,b,g⟩
          change f i j x ≤ cleanPairs L A B x at m
          omega
        omega
      omega
    simp [emptyAt,z]
  have q := census_mono 1 1 t
  rw [census_add,census_add] at q
  change subtotal K (emptyAt L) ≤ subtotal K (dirtyCount L A) + subtotal K (dirtyCount L B) +
    subtotal K (cleanPairs L A B) at q
  have p : 2*subtotal K (dirtyCount L A) ≤ 5*subtotal K (high L) := dirty cov wa K sa
  have r : 2*subtotal K (dirtyCount L B) ≤ 5*subtotal K (high L) := dirty cov wb K sb
  have := pair_budget cov wa wb safe sub sa sb
  omega

/-- Simultaneous activity pays strictly more than its volume. -/
theorem joint (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (safe : QuietCut L A) (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K)
    (onA : ∀ x, K x ≠ 0 → active L A x = 1)
    (onB : ∀ x, K x ≠ 0 → active L B x = 1) :
    622*census 1 1 K ≤ 605*subtotal K (count L) := by
  have q := crossing cov wa wb safe sub sa sb onA onB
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

end Ternary.Active.Refine.Cascade.Outer
