import Ternary.VeeryObstruction

/-! Sharp dyadic directional quotes and a four-direction corollary. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def charge (r : Point d) (b : Box d) (e : Item d) (i : Nat) : Nat :=
  if edge r b e.1 ≠ 0 ∧ slot r e.1 = i then firstFee r e else 1

def peak (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) :=
  L.foldr (fun e n => max (charge r b e i) n) 1

theorem peak_covers (L : List (Item d)) (r : Point d) (b : Box d) :
    Covers L r b (peak L r b) := by
  induction L with
  | nil => exact ⟨fun _ => Nat.le_refl _,fun _ he => by contradiction⟩
  | cons a L ih =>
    refine ⟨fun i => Nat.le_trans (ih.1 i) (Nat.le_max_right _ _),?_⟩
    intro e he x
    rcases List.mem_cons.mp he with k|k
    · subst a
      change firstFee r e ≤ max (charge r b e (slot r e.1)) _
      rw [charge,ite_eq_left ⟨x,rfl⟩]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih.2 e k x) (Nat.le_max_right _ _)

theorem reciprocal_extrema {a b x y t : Nat} (u : a*x = t) (v : b*y = t) :
    max a b * min x y = t := by
  apply Nat.le_antisymm
  · rcases Nat.le_total a b with h|h
    · rw [Nat.max_eq_right h,← v]
      exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    · rw [Nat.max_eq_left h,← u]
      exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  · rcases Nat.le_total x y with h|h
    · rw [Nat.min_eq_left h,← u]
      exact Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    · rw [Nat.min_eq_right h,← v]
      exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)

theorem peak_exact (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) :
    peak L r b i * quote L r b i = 2^d := by
  induction L with
  | nil => exact Nat.one_mul _
  | cons e L ih =>
    refine reciprocal_extrema (a := charge r b e i) (b := peak L r b i)
      (x := limit r b e i) (y := quote L r b i) ?_ ih
    by_cases t : edge r b e.1 ≠ 0 ∧ slot r e.1 = i
    · rw [charge,ite_eq_left t,← t.2]
      exact exact_fee r b e t.1
    · simp [charge,limit,t]

theorem min_width {B : List (Box d)} (x : Heavy (tag B []) r (b,false)) :
    2 ≤ bridges r b := by
  have e := x.1
  change ¬ Enough 1 (2^(bridges r b)) (2^d) (market (tag B []) r b) at e
  by_cases h : 2 ≤ bridges r b
  · exact h
  rcases (show bridges r b = 0 ∨ bridges r b = 1 by omega) with y|y <;>
    simp [Enough,y] at e <;> omega

theorem four_cheap {B : List (Box d)} (q : Double B) (r : Point d)
    (h : ∀ b ∈ B, matchesAt r b = 0 → 2 ≤ bridges r b →
      4 ≤ (List.filter (fun i => decide (peak (tag B []) r b i ≤ 1)) (axes r b)).length) :
    2^d < B.length := by
  apply Nat.lt_of_not_ge
  intro v
  obtain ⟨b,hb,g,w⟩ := obstruction q v r
  have t := (w.2 _ (peak_covers _ _ _)).2 1 (by decide)
  have z := h _ hb g (min_width w)
  exact Nat.not_lt_of_le z (by simpa [Tropicbird.units] using t)

end Ternary.Veery
