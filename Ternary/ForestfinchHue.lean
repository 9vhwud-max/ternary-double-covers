import Ternary.WhitefacePositive

/-! All three singleton colours are forced after pooling by exact tail. -/
namespace Ternary.Forestfinch
open Lower Chart
set_option maxHeartbeats 5160000
set_option maxRecDepth 5166

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing
open Whydah
open Quelea
open Nestingbird
open Whiteface

def uniform (v : Fin 3) : (d : Nat) → Point d
  | 0 => ()
  | d+1 => (v,uniform v d)

theorem fixed (v : Fin 3) (i : Fin d) : axis (uniform v d) i = v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

abbrev Tail (i : Fin d) := Box (left (cut i true))

noncomputable def tone (L : List (Item d)) (i : Fin d) (v : Fin 3) :=
  net L (cut i true) (uniform v d)

theorem tone_sum (L : List (Item d)) (i : Fin d) (v : Fin 3) (c : Tail i) :
    tone L i v c = zsum L (fun a =>
      if key (cut i true) a = c then price a * cell v (axis a.1 i) true else 0) := by
  unfold tone net netAt
  simp only [value,fixed]

theorem required (h : Covers L) (hf : Below d) (hl : L.length < 2^d)
    (i : Fin d) (v : Fin 3) :
    ∃ c ∈ images L (cut i true), tone L i v c < 0 := by
  apply Classical.byContradiction
  intro hn
  have ht : Light (images L (cut i true)) (tone L i v) :=
    fun c hc => Int.le_of_not_gt fun he => hn ⟨c,hc,he⟩
  exact Nat.not_lt_of_le (one_axis h hf i ht) hl

theorem forces {v : Fin 3} {c : Tail i} (he : tone L i v c < 0) :
    ∃ a ∈ L, key (cut i true) a = c ∧ axis a.1 i = .one v := by
  obtain ⟨a,ha,e,t⟩ := negative_member he
  refine ⟨a,ha,e,?_⟩
  rw [value,fixed] at t
  apply Classical.byContradiction
  intro hn
  have hp : 0 ≤ price a := by unfold price; split <;> decide
  exact Int.not_le_of_gt t (Int.mul_nonneg hp (signs v _ hn true).1)

end Ternary.Forestfinch
