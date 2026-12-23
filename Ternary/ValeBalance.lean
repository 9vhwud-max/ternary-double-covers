import Ternary.ValeFive

/-! The only numerically possible four-way profile at a shortfall
of three has two empty, exact faces. Work with total face costs
to avoid truncating any negative deficits. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


def Row (T x c : Nat) :=
  (0 < x → x ≤ 9 → T+1 ≤ c) ∧ (x ≤ 14 → T ≤ c) ∧
  (x ≤ 16 → T ≤ c+1) ∧ T ≤ c+2

theorem atMostFour {x c : Fin 3 → Nat} {T : Nat} (n : sum3 x ≤ 34)
    (p : ∀ j, Row T (x j) (c j)) : 3*T ≤ sum3 c+4 := by
  have u := p 0;have v := p 1;have w := p 2
  simp only [Row,sum3] at u v w n ⊢;omega

theorem atMostTwo {x c : Fin 3 → Nat} {T : Nat} (n : sum3 x ≤ 34)
    (p : ∀ j, Row T (x j) (c j)) (e : sum3 x ≤ 31 ∨ ∀ j, 0 < x j) :
    3*T ≤ sum3 c+2 := by
  have l (j) :
      (x j≤14 ∧ T≤c j ∧ (0 < x j → x j ≤ 9 → T+1≤c j)) ∨
      (15≤x j ∧ T≤c j+1) ∨ (17≤x j ∧ T≤c j+2) := by
    have r := p j;unfold Row at r;omega
  have small : sum3 x ≤ 31 ∨ (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) :=
    e.imp_right fun a => ⟨a 0,a 1,a 2⟩
  unfold sum3 at n small ⊢
  rcases l 0 with u|u|u <;> rcases l 1 with v|v|v <;>
    rcases l 2 with w|w|w <;> omega

theorem tight {x c : Fin 3 → Nat} {T : Nat} (n : sum3 x ≤ 29)
    (p : ∀ j, Row T (x j) (c j)) (e : sum3 x ≤ 24 ∨ ∀ j, 0 < x j)
    (z : sum3 c+2 ≤ 3*T) : ∃ v, ∀ j, j ≠ v → x j=0 ∧ c j=T := by
  have l (j) := p j
  have u := l 0;have v := l 1;have w := l 2
  have small : sum3 x ≤ 24 ∨ (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) :=
    e.imp_right fun a => ⟨a 0,a 1,a 2⟩
  simp only [Row,sum3] at u v w n z small
  have a : 17 ≤ x 0 ∨ 17 ≤ x 1 ∨ 17 ≤ x 2 := by omega
  rcases a with k|k|k
  · refine ⟨0,?_⟩;intro j y;rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> omega
  · refine ⟨1,?_⟩;intro j y;rcases (show j=0 ∨ j=2 by omega) with rfl|rfl <;> omega
  refine ⟨2,?_⟩;intro j y;rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega

theorem forced {x c : Fin 3 → Nat} {T s m f b u : Nat} (n : s ≤ 23) (z : 12 ≤ f)
    (a : f+sum3 x=2*s) (k : u+sum3 c=2*m+sum3 x)
    (l : 3*b+f ≤ s) (low : ∀ j, 2*b ≤ x j)
    (p : ∀ j, Row T (x j) (c j)) (g : Steps T f (u+b)) (bad : s+m+3 ≤ 2*T) :
    b=0 ∧ f+u+4 ≤ T ∧ ∃ v, ∀ j, j ≠ v → x j=0 ∧ c j=T := by
  have h := atMostFour (by omega : sum3 x ≤ 34) p
  have j : sum3 x ≤ 31 ∨ ∀ i, 0 < x i := by
    by_cases r : b=0
    · unfold Steps at g;left;omega
    right;intro i;have := low i;omega
  have r := atMostTwo (by omega) p j
  have y : 17 ≤ f ∧ T ≤ f+u+4 ∧ f+u+4 ≤ T ∧ (b=0 → 22 ≤ f) := by
    unfold Steps at g;omega
  obtain ⟨v,q⟩ := tight (by omega) p (by
    by_cases w : b=0
    · left;omega
    right;intro i;have := low i;omega) (by omega)
  have b0 : b=0 := by
    by_cases t : (0 : Fin 3)=v
    · have := q 1 (by omega);have := low 1;omega
    have := q 0 t;have := low 0;omega
  exact ⟨b0,y.2.2.1,v,q⟩

end Ternary.Vale
