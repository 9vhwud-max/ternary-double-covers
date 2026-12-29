import Ternary.KnotMoment

/-! A logarithmic sufficient condition even with no maximum degree bound. -/
namespace Ternary.Knot
open Lower Chart
set_option maxHeartbeats 4360000
set_option maxRecDepth 4366

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
open Smew
open Snowfinch
theorem mixed (h : Double L) (k p q : Nat) (w : 0<q)
    (f : q*far k L ≤ 2^(k+1)*(p*CometInd.edges L))
    (u : (q*(1+4*k)+p)*CometInd.edges L ≤ q*((4+10*k)*L.length)) : 2^d≤L.length := by
  apply Snowfinch.sufficient h k
  apply Nat.le_of_mul_le_mul_left _ w
  have := Nat.mul_le_mul_left (2^(k+1)) u
  grind

theorem tilted (h : Double L) (k p q : Nat) (w : 0<q)
    (v : q*moment L ≤ (q+2^(k+1)*p)*(2*CometInd.edges L))
    (u : (q*(1+4*k)+p)*CometInd.edges L ≤ q*((4+10*k)*L.length)) : 2^d≤L.length := by
  apply mixed h k p q w _ u
  have t := Nat.mul_le_mul_left q (second L k)
  grind

theorem logarithmic (h : Double L) (k : Nat)
    (v : 4*moment L ≤ (4+2^(k+1))*(2*CometInd.edges L))
    (u : (5+16*k)*CometInd.edges L ≤ (16+40*k)*L.length) : 2^d≤L.length := by
  apply tilted h k 1 4 (by decide)
  · simpa only [Nat.mul_one] using v
  · grind

theorem maximum (h : Double L) (k : Nat) (a : Swamphen.MaxDegree L (1+2^k))
    (u : (21+16*k)*CometInd.edges L ≤ (56+40*k)*L.length) : 2^d≤L.length := by
  apply logarithmic h (k+1)
  · have := Nat.mul_le_mul_left 4 (upper a)
    rw [Nat.pow_succ _ (k+1),Nat.pow_succ _ k]
    grind
  · grind

end Ternary.Knot
