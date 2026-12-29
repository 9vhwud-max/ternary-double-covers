import Ternary.ForestfinchTriad

/-! Express all three physical sections using one common list of tail boxes. -/
namespace Ternary.Antbird
open Lower Chart
set_option maxHeartbeats 5170000
set_option maxRecDepth 5176

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}

noncomputable abbrev rows (L : List (Item d)) (i : Fin d) := images L (cut i true)

abbrev strip (i : Fin d) := key (cut i true)

def val (i : Fin d) (v : Fin 3) (a : Item d) :=
  price a * cell v (axis a.1 i) false

noncomputable def level (L : List (Item d)) (i : Fin d) (v : Fin 3) :=
  netAt L (strip i) (val i v)

def arm (i : Fin d) (v : Fin 3) (a : Item d) :=
  price a * cell v (axis a.1 i) true

theorem rate (L : List (Item d)) (i : Fin d) (v : Fin 3) :
    tone L i v = netAt L (strip i) (arm i v) := by
  funext c
  exact tone_sum L i v c

theorem one_column (v : Fin 3) (s : Side) :
    2 * cell v s false + cell v s true =
      cell 0 s true + cell 1 s true + cell 2 s true := by
  cases s <;> rename_i t <;> revert v t <;> decide

theorem link (L : List (Item d)) (i : Fin d) (v : Fin 3) (c : Tail i) :
    2 * level L i v c + tone L i v c =
      tone L i 0 c + tone L i 1 c + tone L i 2 c := by
  simp only [rate,level,netAt]
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [zsum_cons]
    have ht : 2 * val i v a + arm i v a = arm i 0 a + arm i 1 a + arm i 2 a := by
      unfold val arm
      rw [Int.mul_left_comm,← Int.mul_add,one_column,Int.mul_add,Int.mul_add]
    split <;> omega

theorem unsigned (L : List (Item d)) (i : Fin d) (v : Fin 3) (c : Tail i) :
    0 ≤ level L i v c := by
  apply zsum_nonneg
  intro a _
  split
  · have hn (s : Side) : 0 ≤ cell v s false := by
      cases s <;> rename_i x <;> revert v x <;> decide
    exact Int.mul_nonneg (Int.le_of_lt (price_ge a)) (hn _)
  exact Int.le_refl _

end Ternary.Antbird
