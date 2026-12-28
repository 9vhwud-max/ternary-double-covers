import Ternary.RailbirdPersonal

/-! A joint recursion for pooling the individually discarded half-units. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

variable {α : Type}

/-- A simultaneous collection of signals, one per occurrence in S. -/
def lower (f : α → Signal (d+1)) (u : Cut) : α → Signal d := fun i => cut (f i) u

def together (S : List α) (f : α → Signal d) : Signal d :=
  fun w => total S (fun i => f i w)%2

def base (S : List α) (f : α → Signal d) := total S (fun i => save (f i))
def hits (S : List α) (f : α → Signal (d+1)) := total S (fun i => pulse (f i))

/-- Largest extra saving allowed by simultaneous losses of half-units. -/
def spill {α : Type} (S : List α) : {d : Nat} → (α → Signal d) → Nat
  | 0, _ => 0
  | _+1, f => (hits S f + Greylag.four (fun u => spill S (lower f u)))/2

theorem children (S : List α) (f : α → Signal (d+1)) :
    Greylag.four (fun u => base S (lower f u))=2*base S f+hits S f := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    have h (u : Cut) : base (a::S) (lower f u)=save (cut (f a) u)+base S (lower f u) := rfl
    simp only [h,four_add,split_save,ih]
    simp only [base,hits,total_cons]
    omega

theorem step_save (S : List α) (f : α → Signal 0) : save (together S f)≤base S f := by
  change total S (fun i => f i ())%2%2≤total S (fun i => f i ()%2)
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [total_cons,total_cons,Nat.add_mod]
    omega

theorem together_price (S : List α) (f : α → Signal d) :
    save (together S f)≤base S f+spill S f := by
  induction d with
  | zero => exact step_save S f
  | succ d ih =>
    have g := four_mono (fun u => ih (lower f u))
    rw [four_add,children] at g
    change Greylag.four (fun u => save (cut (together S f) u))≤_ at g
    rw [save,spill]
    omega

end Ternary.Railbird
