import Ternary.FruitcrowPatterns

/-! The budgets at all eight types of three-dimensional windows. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

theorem card (V : List (List (Box 3))) :
    V.length=freq V t0+freq V t1+freq V t2+freq V t3+
      freq V t4+freq V t5+freq V t6+freq V t7 := by
  simpa [total_const] using sum_eight V (fun _ => 1)

def Costs (p x y z a b c q : Nat) :=
  1≤p ∧
  3≤p+2*x ∧
  3≤p+2*y ∧
  3≤p+2*z ∧
  9≤p+2*y+2*z+6*a ∧
  9≤p+2*x+2*z+6*b ∧
  9≤p+2*x+2*y+6*c ∧
  27≤p+2*x+2*y+2*z+6*a+6*b+6*c+18*q

theorem projected (h : Filled V) : Costs
    (freq V t0) (freq V t1) (freq V t2) (freq V t3)
    (freq V t4) (freq V t5) (freq V t6) (freq V t7) := by
  have r (z) := price h z
  have a (z) := Nat.le_trans (r z) (Nat.le_of_eq (sum_eight V (fun s => cap s z)))
  have y0 : 1≤1*freq V t0+0*freq V t1+0*freq V t2+0*freq V t3+
      0*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7 := a t0
  have y1 : 3≤1*freq V t0+2*freq V t1+0*freq V t2+0*freq V t3+
      0*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7 := a t1
  have y2 : 3≤1*freq V t0+0*freq V t1+2*freq V t2+0*freq V t3+
      0*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7 := a t2
  have y3 : 3≤1*freq V t0+0*freq V t1+0*freq V t2+2*freq V t3+
      0*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7 := a t3
  have y4 : 9≤1*freq V t0+0*freq V t1+2*freq V t2+2*freq V t3+
      6*freq V t4+0*freq V t5+0*freq V t6+0*freq V t7 := a t4
  have y5 : 9≤1*freq V t0+2*freq V t1+0*freq V t2+2*freq V t3+
      0*freq V t4+6*freq V t5+0*freq V t6+0*freq V t7 := a t5
  have y6 : 9≤1*freq V t0+2*freq V t1+2*freq V t2+0*freq V t3+
      0*freq V t4+0*freq V t5+6*freq V t6+0*freq V t7 := a t6
  have y7 : 27≤1*freq V t0+2*freq V t1+2*freq V t2+2*freq V t3+
      6*freq V t4+6*freq V t5+6*freq V t6+18*freq V t7 := a t7
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at y0 y1 y2 y3 y4 y5 y6 y7
  exact ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩

end Ternary.Fruitcrow
