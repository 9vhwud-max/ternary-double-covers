import Ternary.AntbirdSlices

/-! Pool the total strip mass and its original occurrence count. -/
namespace Ternary.Dovesong
open Lower Chart
set_option maxHeartbeats 5180000
set_option maxRecDepth 5186

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird

noncomputable def spans (L : List (Item d)) (i : Fin d) (c : Tail i) :=
  level L i 0 c + level L i 1 c + level L i 2 c

noncomputable def copiesAt (L : List (Item d)) (i : Fin d) :=
  units L (strip i) (fun _ => 1)

theorem spans_signed (L : List (Item d)) (i : Fin d) (c : Tail i) :
    spans L i c = tone L i 0 c + tone L i 1 c + tone L i 2 c := by
  have h₀ := link L i 0 c
  have h₁ := link L i 1 c
  have h₂ := link L i 2 c
  unfold spans
  omega

theorem complement (L : List (Item d)) (i : Fin d) (v : Fin 3) (c : Tail i) :
    tone L i v c = spans L i c - 2 * level L i v c := by
  rw [spans_signed]
  have := link L i v c
  omega

theorem split_signal (h : Covers L) (i : Fin d) (x y : Tail i → Int)
    (he : ∀ c, 2 * x c + y c = spans L i c)
    (hy : Exact (rows L i) y) : Exact (rows L i) x :=
  equation _ _ _ _ _ _ he hy
    (exact_level h i 0) (exact_level h i 1) (exact_level h i 2)

theorem counted (L : List (Item d)) (i : Fin d) :
    total (rows L i) (copiesAt L i) = L.length := by
  unfold rows images copiesAt strip
  rw [units_sum]
  induction L with
  | nil => rfl
  | cons a L ih => rw [total_cons,ih,List.length_cons,Nat.add_comm]

end Ternary.Dovesong
