import Ternary.HoneybuzzardRises

/-! Three distinct singleton deficit tails are forced in one two-graph component. -/
namespace Ternary.Honeybuzzard
open Lower Chart
set_option maxHeartbeats 5270000
set_option maxRecDepth 5276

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
open Pettybird
open Mountainwren
open Helmetbill
variable {u : Fin 3} {A B : Tail i → Prop}
open Thickknee
open Tropicfinch

theorem three_in_one {D M : List (Box d)} (h : DawnMix.Mixed D M) (hf : Below d)
    (hl : D.length + M.length < 2^d) (i : Fin d)
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u) :
    ∃ a b c : Tail i, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ t ∈ tag D M, strip i t = a ∧ axis t.1 i = .one v) ∧
      (∃ t ∈ tag D M, strip i t = b ∧ axis t.1 i = .one w) ∧
      (∃ t ∈ tag D M, strip i t = c ∧ axis t.1 i = .one u) ∧
      Walk (rows (tag D M) i) (JointEdge (tag D M) i v w u) a b ∧
      Walk (rows (tag D M) i) (Edge (tag D M) i w u) b c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc⟩ := joint h hf hl i v w u
  refine ⟨a,b,c,?_,?_,?_,forces ha,forces hb,forces hc,hab,hbc⟩
  · intro e; subst b; exact hvw (unique_colour ha hb)
  · intro e; subst c; exact hvu (unique_colour ha hc)
  intro e; subst c; exact hwu (unique_colour hb hc)

end Ternary.Honeybuzzard
