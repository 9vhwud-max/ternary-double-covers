import Ternary.SilverbillChildren

/-! An end-local parity bound on nonempty rows. -/
namespace Ternary.Silverbill
open Lower Chart
set_option maxHeartbeats 4270000
set_option maxRecDepth 4276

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
def row (L : List (Box d)) (x : Window d) :=
  if Active.count L x=0 then 0 else total L fun b => polarity L b x

theorem gather (L : List (Box d)) (x : Window d) :
    sumI (fun i => chargeAt L i x)=row L x := by
  by_cases e : Active.count L x=0
  · simp [chargeAt,row,e,Meadowlark.uniform_sum]
  simp only [chargeAt,row,e,ite_false,polarity,sumI_swap]

theorem column_pay (h : Double L) (i : Fin d) :
    census 1 1 (need L i)≤census 1 1 (chargeAt L i) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [transverse _ i,transverse (chargeAt L i) i]
    exact census_mono 1 1 (send h i)

theorem parity_bound (h : Double L) :
    6*4^d≤3*(2^d*L.length)+census 1 1 (row L) := by
  have a := census_mono 1 1 (Skatebird.collect h)
  rw [census_const,census_add,census_mul,census_count,census_sumI] at a
  rw [show 1+3*1=4 by decide] at a
  have t := sumI_mono (column_pay h)
  conv at t => rhs;rw [←census_sumI]
  simp only [gather] at t
  change _ ≤ census 1 1 (Silverbill.row L) at t
  omega

end Ternary.Silverbill
