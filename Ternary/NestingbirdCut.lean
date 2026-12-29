import Ternary.NestingbirdMeet

/-! Locate the crossing on an underfunded panel itself. -/
namespace Ternary.Nestingbird
open Lower Chart
set_option maxHeartbeats 5140000
set_option maxRecDepth 5146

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

def Leaks (L : List (Item d)) (q : Panel d) (r : Point d) :=
  ∃ a ∈ L, inside q (base r a.1) = 0 ∧ ∃ m, inside q m = 1 ∧ bid r m a ≠ 0

theorem closed_panel (h : Covers L) (hf : DawnMix.Floor (left q))
    (hn : ¬ Leaks L q r) :
    2^left q + lost L q r ≤ rent L q r := by
  have isolated (a : Item d) (ha : a ∈ L) (hx : amount q r a ≠ 0)
      (hu : anchor q r a = 0) : False :=
    hn ⟨a,ha,hu,(touches q r a).mp hx⟩
  have hc : Light (images L q) (net L q r) := by
    intro c _
    apply Int.le_of_not_gt
    intro g
    obtain ⟨a,ha,_,hv,he,_⟩ := deficit g
    exact isolated a ha (Int.ne_of_lt hv) he
  have he : Graywing.bonus L q r = 0 :=
    no_bonus fun a ha hv hb _ => isolated a ha (Int.ne_of_gt hv) hb
  simpa only [he,Nat.add_zero] using local_bound h hc hf

theorem crossing (h : Covers L) (hf : DawnMix.Floor (left q))
    (hn : rent L q r < 2^left q) : Leaks L q r := by
  apply Classical.byContradiction
  intro he
  have := closed_panel h hf he
  omega

theorem every_tiling {P : List (Panel d)} (h : Covers L)
    (hf : Below d) (hs : L.length < 2^d) (ht : Tiling P) (hp : Proper P)
    (r : Point d) : ∃ q ∈ P, rent L q r < 2^left q ∧ Leaks L q r := by
  obtain ⟨q,hq,hh⟩ := underfull ht r hs
  exact ⟨q,hq,hh,crossing h (hf _ (hp q hq)) hh⟩

end Ternary.Nestingbird
