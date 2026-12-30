import Ternary.AntvireoLayer

/-! Forcing a top rank bill from an almost saturated width. -/
namespace Ternary.Antvireo
open Lower Chart
set_option maxHeartbeats 5630000
set_option maxRecDepth 5636

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch
open Blacktop

theorem each_width {b : Nat} (prev : StarFloor d b) (h : StarLit B)
    (i : Fin (d+1)) : 3*b≤width B i := by
  rw [width_sum,sum3]
  have f (v) := prev _ (letters h i v)
  have := f 0
  have := f 1
  have := f 2
  omega

theorem other_widths {b : Nat} (prev : StarFloor d b) (h : StarLit B)
    (i : Fin (d+1)) : width B i+d*(3*b)≤sumI (width B) := by
  have e := each_width prev h
  have t : ∀ j, 3*b+((width B i-3*b)*(if j=i then 1 else 0))≤width B j := by
    intro j
    by_cases z : j=i
    · subst j
      simp only [ite_true,Nat.mul_one]
      have := e i
      omega
    simp only [z,ite_false,Nat.mul_zero,Nat.add_zero]
    exact e j
  have y := sumI_mono t
  rw [sumI_add,uniform_sum,sumI_mul,sumI_delta,Nat.mul_one,Nat.succ_mul] at y
  omega

theorem pressure_four {L : List (Box 4)} (h : StarLit L) (m : L.length=20) :
    C L 0=0 ∧ sumI (width L)≤133 ∧ sumI (width L)≤128+C L 4 := by
  have x := sumI_mono (each_width (b:=11) (fun _ => three) h)
  rw [uniform_sum] at x
  have := rank_two h
  have := rank_high h
  have := rank_last h
  have := point_even h
  have := count_four L
  have := widths_four L
  omega

end Ternary.Antvireo
