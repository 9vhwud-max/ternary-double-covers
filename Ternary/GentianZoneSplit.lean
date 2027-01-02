import Ternary.GentianZoneEndpoints

/-! Exact summation over the two marked head symbols. -/
namespace Ternary.GentianZone
open Cycle Lift
set_option maxHeartbeats 17870000
set_option maxRecDepth 17876

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
theorem symbols (s : Side) (v : Bool) (f : Cut → Nat) :
    see true none s * f none +
      (see true (some 0) s * f (some 0) + see true (some 1) s * f (some 1)
       + see true (some 2) s * f (some 2)) =
      f (endAt s v) + f (endAt s (!v)) := by
  cases s with
  | one a =>
    have h : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases h with rfl|rfl|rfl <;> cases v <;>
      simp [see,overlap,Side.hit,endAt] <;> omega
  | omitOne a =>
    have h : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases h with rfl|rfl|rfl <;> cases v <;>
      simp [see,overlap,Side.hit,endAt,
        show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
        show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] <;> omega

theorem step (B : Box (n+1)) (v : Bool) (f : Window (n+1) → Nat) :
    within B f=within B.2 (fun x => f (endAt B.1 v,x)) +
      within B.2 (fun x => f (endAt B.1 (!v),x)) := by
  unfold within
  rw [census,←census_add]
  apply congrArg
  funext x
  simp only [seen,Nat.one_mul,Nat.mul_assoc]
  exact symbols B.1 v (fun y => seen true x B.2 * f (y,x))

end Ternary.GentianZone
