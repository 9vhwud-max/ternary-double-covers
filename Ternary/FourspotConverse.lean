import Ternary.FourspotFill

/-! Equivalence within the local budget and the resulting obstruction. -/
namespace Ternary.Fourspot
open Lower Chart
set_option maxHeartbeats 5200000
set_option maxRecDepth 5206

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin

theorem from_safe {y : Tail i → Int} (hb : Safe L i y) (he : Exact (rows L i) y) :
    Fill L i (fun c => y c = 2) := by
  constructor
  · intro c hc h
    have := hb.1 c
    obtain ⟨_,h₁,h₂⟩ := hb.2 c hc
    change y c = 2 at h
    unfold Allowed
    omega
  intro p
  have hh (c) (hc : c ∈ rows L i) :
      trial L i (fun t => y t = 2) c = y c := by
    have := hb.1 c
    have h₁ := (hb.2 c hc).1
    have h₂ := cap he (fun t ht => (hb.2 t ht).1) c hc
    unfold trial
    split <;> omega
  refine Eq.trans ?_ (he p)
  apply Int.le_antisymm <;> apply zsum_le <;> intro c hc <;> rw [hh c hc] <;> exact Int.le_refl _

theorem equivalent (L : List (Item d)) (i : Fin d) :
    (∃ y : Tail i → Int, Safe L i y ∧ Exact (rows L i) y) ↔
    ∃ H, Fill L i H := by
  constructor
  · rintro ⟨_,hs,he⟩
    exact ⟨_,from_safe hs he⟩
  rintro ⟨_,hb⟩
  exact ⟨_,safe_fill hb,hb.2⟩

theorem obstruction (h : Covers L) (hf : Below d) (hl : L.length < 2^d)
    (i : Fin d) : ¬ ∃ H, Fill L i H := by
  rintro ⟨_,hh⟩
  exact Nat.not_lt_of_le (partition_test h hf hh) hl

end Ternary.Fourspot
