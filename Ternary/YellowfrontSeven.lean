import Ternary.YellowfrontPairs

/-! In a reduced cover no nonempty component or union has fewer than seven vertices. -/
namespace Ternary.Yellowfront
open Lower Chart
set_option maxHeartbeats 4870000
set_option maxRecDepth 4876

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun

theorem solid_six (h : CometCore.Twice A) (z : Solid A) (e : A.length=6) : Pay A 6 := by
  induction d with
  | zero =>
    match A with
    | [] | [_] => simp at e
    | a::b::B => exact False.elim (z.different (.refl _) (by intro;rfl))
  | succ d ih =>
    by_cases t : Fixed A
    · obtain ⟨s,B,rfl⟩ := t
      rw [lift_length] at e
      exact pay_lift s (ih (twice_strip h) z.strip e)
    exact variable_head h z e t

/-- Applies to a union of any nonempty collection of components. -/
theorem seven (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : 0<A.length) : 7≤A.length := by
  have t := Beecreeper.six h z s p
  by_cases y : A.length=6
  · have g := exchange h z s p
    rw [y] at g
    exact False.elim (g (solid_six (s.left (Pipipi.ordinary h)) (on_part h z s) y))
  omega

end Ternary.Yellowfront
