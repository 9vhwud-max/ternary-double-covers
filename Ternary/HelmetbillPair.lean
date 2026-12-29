import Ternary.HelmetbillWalk

/-! Every colour pair forces a connected pair of actual opposite singleton deficits. -/
namespace Ternary.Helmetbill
open Lower Chart
set_option maxHeartbeats 5240000
set_option maxRecDepth 5246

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

theorem alternating (h : Covers L) (hf : Below d) (hl : L.length < 2^d)
    (i : Fin d) (v w : Fin 3) :
    ∃ c u : Tail i, tone L i v c < 0 ∧ tone L i w u < 0 ∧
      Walk (rows L i) (Edge L i v w) c u := by
  let R := fun c : Tail i =>
    ∃ s, tone L i v s < 0 ∧ Walk (rows L i) (Edge L i v w) s c
  have hg : Selects L i (fun c => if R c then w else v) := by
    apply trade h
    rintro c _ u hu ⟨s,hs,g⟩ he
    exact ⟨s,hs,.step g hu he⟩
  obtain ⟨u,hu,he⟩ := failure h hf hl i _ hg
  change tone L i (if R u then w else v) u < 0 at he
  split at he
  · next e =>
      obtain ⟨s,hs,g⟩ := e
      exact ⟨s,u,hs,he,g⟩
  · next e =>
      exact False.elim (e ⟨u,he,.stay hu⟩)

theorem pair_link (h : Covers L) (hf : Below d) (hl : L.length < 2^d)
    (i : Fin d) (hne : v ≠ w) :
    ∃ a ∈ L, ∃ b ∈ L,
      axis a.1 i = .one v ∧ axis b.1 i = .one w ∧
      strip i a ≠ strip i b ∧
      Walk (rows L i) (Edge L i v w) (strip i a) (strip i b) := by
  obtain ⟨c,u,hc,hu,g⟩ := alternating h hf hl i v w
  obtain ⟨a,ha,he,ht⟩ := forces hc
  obtain ⟨b,hb,he',ht'⟩ := forces hu
  refine ⟨a,ha,b,hb,ht,ht',?_,?_⟩
  · intro heq
    have ec : c = u := he.symm.trans (heq.trans he')
    exact hne (unique_colour hc (by rw [ec];exact hu))
  unfold strip
  rw [he, he']
  exact g

end Ternary.Helmetbill
