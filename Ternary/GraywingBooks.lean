import Ternary.GraywingCoins

/-! Separate positive classes without anchors from overfunded and cancelled ones. -/
namespace Ternary.Graywing
open Lower Chart
set_option maxHeartbeats 5110000
set_option maxRecDepth 5116

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird

noncomputable def paid (L : List (Item d)) (q : Panel d) (r : Point d) :=
  units L (key q) (anchor q r)

noncomputable def bonus (L : List (Item d)) (q : Panel d) (r : Point d) :=
  total (images L q) (fun c => pos (net L q r c) - paid L q r c)

noncomputable def lost (L : List (Item d)) (q : Panel d) (r : Point d) :=
  total (images L q) (fun c => paid L q r c - pos (net L q r c))

theorem balance (L : List (Item d)) (q : Panel d) (r : Point d) :
    support (images L q) (net L q r) + lost L q r =
      rent L q r + bonus L q r := by
  have hb : total (images L q) (paid L q r) = rent L q r :=
    units_sum L (key q) (anchor q r)
  unfold support lost bonus
  rw [← hb,← total_plus,← total_plus]
  congr 1
  funext c
  omega

theorem local_bound (h : Covers L) (hp : Light (images L q) (net L q r))
    (hf : DawnMix.Floor (left q)) :
    2^left q + lost L q r ≤ rent L q r + bonus L q r := by
  rw [← balance]
  exact Nat.add_le_add_right (contracted h hp hf) _

end Ternary.Graywing
