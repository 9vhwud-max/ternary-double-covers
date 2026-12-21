import Ternary.AuroraDenseColour
import Ternary.SurgeAny

/-! A multiset-only lower bound and the exact colour penalty. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {L : List (Box (n+1))} {i : Fin (n+1)}

def raw (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  if bit L i y = 1 then (if count (oddSlice L i none) y = 0 then 3 else 1) else 0

def score (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  sum3 (fun a => prescribed L i a y)

def loss (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  if count (oddSlice L i none) y ≠ 0 ∧
    ((∀ a, count (bin L i (.one a)) y % 2 = 0) ↔ bit L i y = 1) then 1 else 0

theorem visible_count (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :
    count (oddSlice L i none) y = sum3 (fun a => count (bin L i (.one a)) y) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have s : ∀ a, overlap none (.one a) = 1 := by decide
    have p : ∀ a, overlap none (.omitOne a) = 2 := by decide
    unfold oddSlice bin count at ih ⊢
    cases h : axis b i with
    | omitOne v => simp [sum3,h,p] at ih ⊢ <;> omega
    | one v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        simp [sum3,h,s,total_cons] at ih ⊢ <;> omega

private theorem bits (a b c z : Nat) (t : (a+b+c)%2 = 0) (m : z≤1) :
    (a+z)%2 + (b+z)%2 + (c+z)%2 =
      (if z=1 then (if a+b+c=0 then 3 else 1) else 0) +
      2*(if a+b+c≠0 ∧ ((a%2=0 ∧ b%2=0 ∧ c%2=0) ↔ z=1) then 1 else 0) := by
  rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;>
    by_cases u : a%2=0 <;> by_cases v : b%2=0 <;> by_cases w : c%2=0 <;>
    simp [u,v,w] <;> (repeat' split) <;> omega

theorem exact_score (h : Double L) (i : Fin (n+1)) (y : Window n) :
    score L i y = raw L i y + 2*loss L i y := by
  have even : count (oddSlice L i none) y % 2 = 0 := by
    rw [oddSlice_count]
    have p : count L (extendAt y i none) % 4 + 2*carry L (extendAt y i none) = 2 :=
      carry_formula h _
    omega
  let f := fun a => count (bin L i (.one a)) y
  have three : (∀ a, f a % 2 = 0) ↔ f 0 % 2 = 0 ∧ f 1 % 2 = 0 ∧ f 2 % 2 = 0 := by
    constructor
    · exact fun e => ⟨e 0,e 1,e 2⟩
    intro a j;rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> grind
  unfold score raw loss
  unfold f at three
  simp only [visible_count,three]
  rw [visible_count] at even
  exact bits (f 0) (f 1) (f 2) (bit L i y) even (by unfold bit;split <;> omega)

theorem mass_bound (h : Double L) (i : Fin (n+1)) :
    2^n * singles L i + census 1 1 (raw L i) + 2*census 1 1 (loss L i) ≤
      2^n * L.length := by
  have p (y) : raw L i y + 2*loss L i y ≤ hidden L i y := by
    rw [←exact_score h]
    simp only [score,hidden,sum3,←invisible h]
    omega
  have e := census_mono 1 1 p
  change census 1 1 (fun y => raw L i y + 2*loss L i y) ≤
    census 1 1 (fun y => hidden L i y) at e
  simp only [hidden,sum3,census_add,census_count,census_mul] at e
  rw [←bin_sum L i]
  simp only [sum3,Nat.mul_add]
  omega

theorem no_colours (h : Double L)
    (enough : 2^n * 2^(n+1) ≤ 2^n * singles L i + census 1 1 (raw L i)) :
    2^(n+1) ≤ L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  have := mass_bound h i;omega

theorem prefix_comparison (h : Double L) (y : Window n) :
    3*flat L y + rawTest L y ≤ raw L 0 y := by
  have e : count (oddSlice L 0 none) y = trace L y := by
    rw [oddSlice_count];cases n <;> rfl
  have q := double_mod h (none,y)
  rw [←Prism.prefixVolume] at q
  have b : bit L 0 y = 1 ↔ field L 0 (none,y) % 2 = 1 := by
    unfold bit light;split <;> omega
  rw [raw,e];unfold rawTest
  by_cases f : flat L y = 1
  · obtain ⟨z,r,_⟩ := flatOdd h f
    change trace L y = 0 at z
    simp [f,z,b.mpr r]
  have z : flat L y = 0 := ite_eq_right (fun t => f (ite_eq_left t))
  rw [z];(repeat' split) <;> omega

end Ternary.AuroraDense
