import Ternary.GoldenthroatGlue

/-! A unit of additional demand on one occurrence per group. -/
namespace Ternary.Pinkwing
open Lower Chart
set_option maxHeartbeats 5490000
set_option maxRecDepth 5496

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat

/-- A first-occurrence mark is a demand for a unit beyond the baseline. -/
def flag (C : List (Box d)) : Window d → Nat :=
  match C with
  | [] => fun _ => 0
  | b::_ => fun w => mark w b

def demand (V : List (List (Box d))) (w : Window d) :=
  1+total V (fun C => flag C w)

def funds (V : List (List (Box d))) (M : List (Box d)) (w : Window d) :=
  total V (fun C => charge C w)+charge M w

theorem flag_mass (A : List (Box d)) :
    census 1 1 (flag A)=2^d*Greylag.live A := by
  cases A with
  | nil => simp [flag,census_const,Greylag.live]
  | cons b A =>
    rw [show Greylag.live (b::A)=1 by simp [Greylag.live],Nat.mul_one]
    exact unit_marks b

theorem demand_mass (V : List (List (Box d))) :
    census 1 1 (demand V)=2^d*(2^d+Greylag.groups V) := by
  unfold demand Greylag.groups
  rw [census_add,census_const,Nat.one_mul,←Snowcap.commute V flag,Nat.mul_add,
    ←total_scale]
  simp only [flag_mass,←Nat.mul_pow]

theorem funds_mass (V : List (List (Box d))) (M : List (Box d)) :
    census 1 1 (funds V M)=2^d*Greylag.size V M := by
  unfold funds Greylag.size
  rw [census_add,←Snowcap.commute V charge,mark_mass,Nat.mul_add,←total_scale]
  simp only [mark_mass]

end Ternary.Pinkwing
