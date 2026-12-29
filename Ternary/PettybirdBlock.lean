import Ternary.PettybirdSelect

/-! If the signs work independently, simultaneous exactness has to fail somewhere. -/
namespace Ternary.Pettybird
open Lower Chart
set_option maxHeartbeats 5220000
set_option maxRecDepth 5226

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin

theorem failure (h : Covers L) (hf : Below d) (hl : L.length < 2^d) (i : Fin d)
    (f : Tail i → Fin 3) (he : Selects L i f) :
    ∃ c ∈ rows L i, tone L i (f c) c < 0 := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_le (switch h hf i f he
    fun c hc => Int.le_of_not_gt (fun e => hn ⟨c,hc,e⟩)) hl

theorem noncommuting (h : Covers L) (hf : Below d) (hl : L.length < 2^d) (i : Fin d)
    (f : Tail i → Fin 3) (hc : ∀ c ∈ rows L i, 0 ≤ tone L i (f c) c) :
    ∃ p, zsum (rows L i) (fun c => tone L i (f c) c * (hit c p : Int)) ≠ 2 := by
  apply Classical.byContradiction
  intro hn
  have he : Selects L i f := by
    intro p
    apply Classical.byContradiction
    exact fun ht => hn ⟨p,ht⟩
  exact Nat.not_lt_of_le (switch h hf i f he hc) hl

end Ternary.Pettybird
