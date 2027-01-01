import Ternary.TernVoltIntegral

/-! Additivity and homogeneity with no sign convention needed. -/
namespace Ternary.TernVolt
open Cycle Lift
set_option maxHeartbeats 11480000
set_option maxRecDepth 11486

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
theorem sum (f h : Field n) (w : Win n) :
    integral (fun x => f x+h x) w=integral f w+integral h w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | some a => exact ih (fun x => f (grow a x)) (fun x => h (grow a x)) w
    | none =>
      have u (a : Fin 3) := ih (fun x => f (grow a x)) (fun x => h (grow a x)) w
      rw [free,free,free,u 0,u 1,u 2]
      omega

theorem scale (k : Nat) (f : Field n) (w : Win n) :
    integral (fun x => k*f x) w=k*integral f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | some a => exact ih (fun x => f (grow a x)) w
    | none =>
      have u (a : Fin 3) := ih (fun x => f (grow a x)) w
      rw [free,free,u 0,u 1,u 2,Nat.mul_add,Nat.mul_add]

theorem zero (w : Win n) : integral (fun _ => 0) w=0 := by
  simpa using scale 0 (fun _ => 0) w

end Ternary.TernVolt
