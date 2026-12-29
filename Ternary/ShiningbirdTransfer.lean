import Ternary.OwletnightjarExit

/-! Double-counting weighted requests along directed cube edges. -/
namespace Ternary.Shiningbird
open Lower Chart
set_option maxHeartbeats 5040000
set_option maxRecDepth 5046

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser
open Myrtlefinch
open Owletnightjar

/-- A transfer with an arbitrary nonnegative integral cost on each edge. -/
theorem flip_budget (f g : Word Bool d → Nat) (w : Word Bool d → Fin d → Nat)
    (u v : Nat)
    (outflow : ∀ m, u * f m ≤ sumI (fun i => w m i * g (other m i)))
    (inflow : ∀ m, sumI (fun i => w (other m i) i) ≤ v) :
    u * maskSum d f ≤ v * maskSum d g := by
  have hn (i : Fin d) :
      maskSum d (fun m => w m i * g (other m i)) =
      maskSum d (fun m => g m * w (other m i) i) := by
    rw [← mirror (fun m => w m i * g (other m i)) i]
    apply congrArg (maskSum d)
    funext m
    rw [(toggle m i).2.1,Nat.mul_comm]
  have hs := mask_mono outflow
  rw [grow,across] at hs
  simp only [hn] at hs
  rw [← across (fun m i => g m * w (other m i) i)] at hs
  rw [← grow v g]
  apply Nat.le_trans hs
  apply mask_mono
  intro m
  rw [sumI_mul,Nat.mul_comm v]
  exact Nat.mul_le_mul_left _ (inflow m)

noncomputable def requests (L : List (Item d)) (r : Point d) (D : Fan d) :=
  maskSum d (fun m => send L r m D)

noncomputable def supply (L : List (Item d)) (r : Point d) (D : Fan d) :=
  maskSum d (fun m => receive L r m D)

theorem sending_one (hf : send L r m D ≠ 0) : send L r m D = 1 := by
  simp [send,signAt,(awake hf).1,(awake hf).2.1]

end Ternary.Shiningbird
