import Ternary.MurreStack

/-! Arbitrary even lists realized by actual exact double covers in logarithmic codimension. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def short (B : List (Box (d+k))) (y : Point d) (x : Point k) :=
  2 - tally B (glue x y)

theorem missing (A : List (Box d)) (k : Nat) (y : Point d) :
    Valid (short (place (grid k) A) y) := by
  intro x
  have e := cap (grid k) A x y
  rw [one_sum] at e
  unfold short
  omega

theorem parity (A : List (Box d)) (k : Nat) (fit : A.length ≤ 3^k)
    (h : ∀ y, tally A y % 2 = 0) (y : Point d) :
    weight (short (place (grid k) A) y) % 2 = 0 := by
  let g x := tally (place (grid k) A) (glue x y)
  have a : ∀ x, short (place (grid k) A) y x + g x = 2 := by
    intro x
    have e := cap (grid k) A x y
    rw [one_sum] at e
    unfold short g
    omega
  have b : total (grid k) (short (place (grid k) A) y) + total (grid k) g =
      2 * (grid k).length := by
    rw [← total_plus]
    simp only [a,total_const]
  have e : total (grid k) g = tally A y :=
    place_sum _ _ (by rw [grid_size];exact fit) y
  rw [e] at b
  have := h y
  unfold weight
  omega

/-- Universal realization with one auxiliary site per occurrence,
no loss of order, and no restriction on coincidences in the original list. -/
theorem engine (A : List (Box d)) (k : Nat) (fit : A.length ≤ 3^(k+1))
    (h : ∀ y, tally A y % 2 = 0) :
    ∃ F : Point d → List (Box (k+1)), (∀ p, Dims (F p)) ∧
      Double (place (grid (k+1)) A ++ repairs (grid d) F) ∧
      strip d (k+1) (place (grid (k+1)) A ++ repairs (grid d) F) = A := by
  let B := place (grid (k+1)) A
  have e (y : Point d) : ∃ E : List (Box (k+1)), Dims E ∧ ∀ x, tally E x = short B y x :=
    exact_edges _ (missing A (k+1) y) (parity _ _ fit h y)
  let F (y) := Classical.choose (e y)
  have q (y) : Dims (F y) ∧ ∀ x, tally (F y) x = short B y x :=
    Classical.choose_spec (e y)
  refine ⟨F,fun y => (q y).1,?_,?_⟩
  · intro z
    obtain ⟨x,y,rfl⟩ : ∃ x : Point (k+1), ∃ y : Point d, glue x y = z :=
      ⟨_,_,divide d (k+1) z⟩
    rw [join_tally,correct,(q y).2]
    have u := cap (grid (k+1)) A x y
    rw [one_sum] at u
    unfold short B
    omega
  · rw [strip_join,no_trace _ _ (fun p => (q p).1),List.append_nil]
    exact strip_place _ _ (by rw [grid_size];exact fit)

theorem realize (A : List (Box d)) (k : Nat) (fit : A.length ≤ 3^(k+1))
    (h : ∀ y, tally A y % 2 = 0) :
    ∃ L : List (Box (d+(k+1))), Double L ∧ strip d (k+1) L = A := by
  obtain ⟨F,_,v,h⟩ := engine A k fit h
  exact ⟨_,v,h⟩

end Ternary.Murre
