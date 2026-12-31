import Ternary.BayjayFringe

/-! Signed coordinate tests with a distinguished positive point. -/
namespace Ternary.Firejay
open Cycle Lift
set_option maxHeartbeats 7270000
set_option maxRecDepth 7276

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}

/-- Local signed decomposition, including a positivity witness for the upper price. -/
structure Query where
  size : Nat
  hi : Side → Nat
  lo : Side → Nat
  z : Hue → Int
  step : Hue → Int
  point : Hue
  mass_ok : total z=size
  split_hi : ∀ s, (hi s : Int)=dot z s+sign s*step (tag s)
  split_lo : ∀ s, (lo s : Int)=dot z s-sign s*step (tag s)
  multiple : ∀ s, size ∣ lo s
  positive : ∀ s, 0<size → 0<s.hit point → 0<hi s

def four (f : Flag → Nat) :=
  f none+f (some 0)+f (some 1)+f (some 2)

def bonus (r : Flag) (q : Query) := if r=none then 0 else q.size

structure Menu where
  test : Flag → Query
  unit : Nat
  pos : 0<unit
  cost : ∀ s, four (fun r => (test r).hi s)=unit
  mass_sum : four (fun r => (test r).size)=2*unit
  quiet_sum : four (fun r => bonus r (test r))=unit
  frozen : ∀ t s, (test (some t)).hi s=(test (some t)).lo s

abbrev Book (n : Nat) := Word Menu n

def volume : {n : Nat} → Book n → Nat
  | 0,_ => 1
  | _+1,A => A.1.unit*volume A.2

theorem positive (A : Book d) : 0<volume A := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos A.1.pos (ih A.2)

end Ternary.Firejay
