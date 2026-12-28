import Ternary.ShoebillSpend

/-! A dimension-free integer recursion for arbitrary union covers. -/
namespace Ternary.Shoebill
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

def minimum : Nat → Nat
  | 0 => 1
  | n+1 => (5*minimum n+2)/3

theorem general (h : Good S f) (e : Covered S f M) :
    minimum d≤Railbird.base S f+M.length := by
  induction d with
  | zero =>
    have y := pooling h e
    rw [spill] at y
    exact y
  | succ d ih =>
    have p (a : Cut) := ih (branch_good h a) (branch_cover e a)
    have t := charge h M
    have := p none;have := p (some 0);have := p (some 1);have := p (some 2)
    rw [minimum];omega

theorem last_two {u : α → Signal 2} {P : List (Box 2)}
    (h : Good S u) (e : Covered S u P) : 4≤Railbird.base S u+P.length :=
  general h e

theorem strengthen {v : α → Signal (d+1)} {P : List (Box (d+1))}
    (h : Good S v) (e : Covered S v P) (k : Nat)
    (n : ∀ a, k≤Railbird.base S (lower v (some a))+(crop (some a) P).length) :
    3*k+2*minimum d≤3*(Railbird.base S v+P.length) := by
  have t := charge h P
  have := general (branch_good h none) (branch_cover e none)
  have := n 0;have := n 1;have := n 2
  omega

end Ternary.Shoebill
