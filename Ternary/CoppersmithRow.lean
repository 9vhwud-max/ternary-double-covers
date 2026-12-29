import Ternary.CoppersmithSpent

/-! Expose all visible splits only on windows with a mark. -/
namespace Ternary.Coppersmith
open Lower Chart
set_option maxHeartbeats 4220000
set_option maxRecDepth 4226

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

def openRow (L : List (Box d)) : Switch d := fun _ x _ => 0<Active.count L x

theorem signal (L : List (Box d)) (z : 0<Active.count L x) (i : Fin d) (b : Box d) :
    gate (openRow L) i x b=1 := by simp [gate,openRow,z]

theorem silent_row (z : Active.count L x=0) (i : Fin d) (u : b∈L) (v : c∈L) :
    toll (openRow L) i x b c=0 := by
  have t (a) (k : a∈L) : oddHit x a=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (show oddHit x a≤Active.count L x from member _ k) (Nat.le_of_eq z))
  simp [sum3,toll,Skatebird.cross,colour,gate,openRow,z,t _ u,t _ v]

theorem unequal_table (s t : Side) :
    disparity s t 1 1=Stoneturner.drop s t+Stoneturner.drop t s := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem offered (z : 0<Active.count L x) (i : Fin d) (b c : Box d) :
    toll (openRow L) i x b c=
      (showSplit i x b c+showSplit i x c b)*lit x b c := by
  rw [Mangotree.amount,signal L z,signal L z,unequal_table]
  unfold showSplit splits visibly
  split <;> simp

def exposedFee (L : List (Box d)) (x : Window d) (b c : Box d) :=
  if Active.count L x=0 then 0 else (exposed x b c + exposed x c b)*lit x b c

theorem total_fee (u : b∈L) (v : c∈L) (x : Window d) :
    sumI (fun i => toll (openRow L) i x b c)=exposedFee L x b c := by
  unfold exposedFee
  split
  · rename_i z
    have e : ∀ n, sumI (fun _ : Fin n => 0)=0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [sumI,ih,Nat.zero_add]
    simp only [silent_row z _ u v,e]
  rename_i z
  simp only [offered (Nat.pos_of_ne_zero z),Crestedlark.multiply,sumI_add,exposed]

end Ternary.Coppersmith
