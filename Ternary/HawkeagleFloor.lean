import Ternary.HawkeagleLight

/-! A lower-dimensional mixed cover from all nonnegative net coefficients. -/
namespace Ternary.Hawkeagle
open Lower Chart
set_option maxHeartbeats 5090000
set_option maxRecDepth 5096

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat

variable {B : List (Box k)} {u : Box k → Int}

theorem as_mixed (h : Exact B u) (hu : Light B u) :
    DawnMix.Mixed (pick B u 1) (pick B u 2) ∧
    (pick B u 1).length + (pick B u 2).length = support B u := by
  have hb (c) (hc : c ∈ B) := And.intro (hu c hc) (cap h hu c hc)
  refine ⟨?_,(split_lists hb (plain k)).1⟩
  intro p
  have g := (split_lists hb p).2.trans (h p)
  omega

theorem floor (h : Exact B u) (hu : Light B u) (hf : DawnMix.Floor k) :
    2^k ≤ support B u := by
  obtain ⟨he,hc⟩ := as_mixed h hu
  rw [← hc]
  exact hf _ _ he

theorem contracted (h : Covers L) (hp : Light (images L q) (net L q r))
    (hf : DawnMix.Floor (left q)) :
    2^left q ≤ support (images L q) (net L q r) :=
  floor (pooled h q r) hp hf

end Ternary.Hawkeagle
