import Ternary.NighthawkPressure

/-! Letters cannot introduce a violation of pressure separation. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

theorem star_clean (h : Start S g) : Clean S (lower g none) := by
  intro x
  exact Nat.le_trans (total_le _ _ _ (fun a m => unspent_high (h.1 a m) x 0)) (h.2 (0,x))

theorem start_letter (h : Start S g) (v) : Start S (lower g (some v)) :=
  ⟨fun a m => high_letter (h.1 a m) v,fun x => h.2 (v,x)⟩

theorem clean_letter (h : Clean S g) (v) : Clean S (lower g (some v)) := by
  intro x
  exact Nat.le_trans (total_le _ _ _ (fun a _ => along_letter (g a) v x)) (h (v,x))

theorem start_good (h : Start S f) : Good S f := fun a m => .inl (h.1 a m)

theorem start_clean (h : Start S f) : Clean S f := by
  intro x
  refine Nat.le_trans (total_le S _ (fun _ => 0) (fun a m =>
    Nat.le_of_eq (low_only (h.1 a m) _))) ?_
  rw [total_const,Nat.zero_mul];decide

theorem silent (h : Start S g) : hits S g=0 := by
  have t : hits S g≤total S (fun _ => 0) := by
    apply total_le
    intro a m
    obtain ⟨C,p,q,u⟩ := h.1 a m
    rw [u,quiet p q];exact Nat.le_refl _
  rw [total_const,Nat.zero_mul] at t;omega

end Ternary.Nighthawk
