import Ternary.ForestfinchHue

/-! The three negative fibres must have different retained boxes. -/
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

theorem incompatible {v w : Fin 3} (hne : v ≠ w) (L : List (Item d))
    (i : Fin d) (c : Tail i) : 0 ≤ tone L i v c + tone L i w c := by
  rw [tone_sum,tone_sum,← zsum_plus]
  apply zsum_nonneg
  intro a _
  split
  · rw [← Int.mul_add]
    have hn (s : Side) : 0 ≤ cell v s true + cell w s true := by
      cases s <;> rename_i x <;> revert v w x <;> decide
    have hp : 0 ≤ price a := by unfold price; split <;> decide
    exact Int.mul_nonneg hp (hn _)
  decide

theorem unique_colour {v w : Fin 3} {c : Tail i}
    (hv : tone L i v c < 0) (hw : tone L i w c < 0) : v = w := by
  apply Classical.byContradiction
  intro hn
  have := incompatible hn L i c
  omega

theorem three (h : Covers L) (hf : Below d) (hl : L.length < 2^d) (i : Fin d) :
    ∃ t : Fin 3 → Tail i, Function.Injective t ∧
      ∀ v, tone L i v (t v) < 0 ∧
        ∃ a ∈ L, key (cut i true) a = t v ∧ axis a.1 i = .one v := by
  have he := required h hf hl i
  let t := fun v => Classical.choose (he v)
  have ht (v : Fin 3) : tone L i v (t v) < 0 := (Classical.choose_spec (he v)).2
  refine ⟨t,?_,fun v => ⟨ht v,forces (ht v)⟩⟩
  intro v w e
  exact unique_colour (ht v) (by rw [e]; exact ht w)

end Ternary.Forestfinch
