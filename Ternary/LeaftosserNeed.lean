import Ternary.LeaftosserSparse

/-! A single four-unit bidder is the only remaining local loss. -/
namespace Ternary.Leaftosser
open Lower Chart
set_option maxHeartbeats 5010000
set_option maxRecDepth 5016

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly

def Hot (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  weight L r m ≤ 1 ∧ revenue L r m = 4 ∧ headcount L r m = 1 ∧ tickets L r m = 0

noncomputable def send (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  if Hot L r m then signAt (-2) L r m D else 0

noncomputable def senders (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total (fans r L) (send L r m)

theorem fires (h : Covers L) (he : weight L r m ≤ 1)
    (ht : headcount L r m + countAt 2 L r m + tickets L r m < 1 + countAt (-2) L r m) :
    Hot L r m := by
  have hh := count_cap L r m
  have hc : headcount L r m ≠ 0 := fun heq =>
    have := no_regular h he heq
    by omega
  have hp : countAt 2 L r m + countAt (-2) L r m = weight L r m := by omega
  have hn := balance_sheet h r m
  rw [complete_signs _ _ _ _ hp] at hn
  unfold countAt at *
  exact ⟨he,by omega,by omega,by omega⟩

theorem vertex_price (h : Covers L) (r : Point d) (m : Word Bool d) :
    1 + countAt (-2) L r m + 2*receivers L r m ≤
    headcount L r m + countAt 2 L r m + tickets L r m + tollAt L r m + senders L r m := by
  by_cases he : 2 ≤ weight L r m
  · have := crowded he
    omega
  have hu : weight L r m ≤ 1 := by omega
  rw [no_receivers hu]
  by_cases ht : headcount L r m + countAt 2 L r m + tickets L r m < 1 + countAt (-2) L r m
  · have hv := fires h hu ht
    have hp : send L r m = signAt (-2) L r m := funext fun _ => ite_eq_left hv
    have hc := hv.2.2.1
    rw [senders,hp]
    unfold countAt at *
    omega
  omega

end Ternary.Leaftosser
