import Ternary.VerdinTest

/-! A parity list and an optional set of retained masks. -/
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

/-- A possible mask under the single-fibre budget. -/
def Allowed (L : List (Item d)) (i : Fin d) (c : Tail i) :=
  2 ≤ spans L i c ∧ spans L i c % 2 = 0 ∧
  ¬ (copiesAt L i c = 1 ∧ spans L i c = 4)

noncomputable def trial (L : List (Item d)) (i : Fin d) (H : Tail i → Prop)
    (c : Tail i) : Int :=
  (spans L i c) % 2 + if H c then 2 else 0

def Fill (L : List (Item d)) (i : Fin d) (H : Tail i → Prop) :=
  (∀ c ∈ rows L i, H c → Allowed L i c) ∧
  Exact (rows L i) (trial L i H)

theorem safe_fill {H : Tail i → Prop} (h : Fill L i H) :
    Safe L i (trial L i H) := by
  constructor
  · intro c
    unfold trial
    split <;> omega
  intro c hc
  have hn : 0 ≤ spans L i c :=
    Int.add_nonneg (Int.add_nonneg (unsigned L i 0 c) (unsigned L i 1 c))
      (unsigned L i 2 c)
  unfold trial
  split
  · next he =>
      have ⟨ha,hb,hd⟩ := h.1 c hc he
      omega
  omega

theorem partition_test (h : Covers L) (hf : Below d)
    {H : Tail i → Prop} (hb : Fill L i H) :
    2^d ≤ L.length :=
  one_test h hf i (trial L i H) (safe_fill hb) hb.2

end Ternary.Fourspot
