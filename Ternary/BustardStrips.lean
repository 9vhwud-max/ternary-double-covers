import Ternary.BustardCapacity

/-! A missing corner leaves only five projected occurrences at a point. -/
namespace Ternary.Bustard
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
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

def foot (u : Box (d+3)) (x : Point d) := hit u.2.2.2 x
def strip (C : List (Box (d+3))) (x : Point d) (a : Fin 3) :=
  total C (fun u => u.1.hit a * foot u x)

theorem line (s : Side) (m : Nat) (h : zed s=0) :
    s.hit 0*m+s.hit 1*m+s.hit 2*m=2*m := by
  have t : ∀ s : Side, zed s=0 → s.hit 0+s.hit 1+s.hit 2=2 := by
    intro v;cases v <;> rename_i w <;> revert w <;> decide
  rw [←Nat.add_mul,←Nat.add_mul,t s h]

theorem each_strip (p : Panel3 C) (x a) :
    cell C x a 0+cell C x a 1+cell C x a 2=2*strip C x a := by
  unfold cell strip
  rw [←total_plus,←total_plus,←total_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u m
  have y := line u.2.1 (foot u x) (p.2.1 _ (List.mem_map_of_mem m))
  unfold entry;unfold foot at *
  rw [←Nat.mul_add,←Nat.mul_add,y]
  ac_rfl

theorem all_strips (p : Panel3 C) (x) :
    strip C x 0+strip C x 1+strip C x 2=2*total C (fun u => foot u x) := by
  unfold strip
  rw [←total_plus,←total_plus,←total_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u m
  exact line _ _ (p.1 u m)

theorem strip_max (p : Panel3 C) (t : Twice C) (x a) : strip C x a≤4 := by
  have := each_strip p x a
  have := cell_max p t x a 0;have := cell_max p t x a 1;have := cell_max p t x a 2
  omega

theorem five (p : Panel3 C) (t : Twice C) (h : avoids C a b) (x) :
    total C (fun u => foot u x)≤5 := by
  have v : strip C x a≤3 := by
    have := blank_cell h x
    have := each_strip p x a
    have := cell_max p t x a 0;have := cell_max p t x a 1;have := cell_max p t x a 2
    rcases show b=0 ∨ b=1 ∨ b=2 by omega with rfl|rfl|rfl <;> omega
  have := strip_max p t x 0;have := strip_max p t x 1;have := strip_max p t x 2
  have := all_strips p x
  rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;> omega

end Ternary.Bustard
