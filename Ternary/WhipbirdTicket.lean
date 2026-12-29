import Ternary.WhipbirdAccount

/-! An affine majorant on dyadic cell sizes. -/
namespace Ternary.Whipbird
open Lower Chart
set_option maxHeartbeats 4260000
set_option maxRecDepth 4266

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
open Coppersmith
open Broadwing
open Striatedfinch Swamphen
variable {A B D : Nat}
def Fits (L : List (Box d)) (k p q A B : Nat) :=
  account L k p q≤2^d*(A*L.length+2*B*CometInd.edges L)

def Low (L : List (Box d)) (k p q A B : Nat) :=
  (4*cap k p q+2*B)*CometInd.edges L+A*L.length ≤ (3*(p+q)+10*cap k p q)*L.length

theorem confirm (h : Double L) (u : 0<p+q) (a : Fits L k p q A B)
    (v : Low L k p q A B) : 2^d≤L.length := by
  have t := Whipbird.weighted h k p q
  have s := Nat.mul_le_mul_left (2^d) v
  unfold Fits at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<6*(p+q)+18*cap k p q by omega)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  grind

def Ticket (D k p q A B : Nat) :=
  ∀ r≤D, rateAt k p q r≤A+B*2^r

theorem loop_depth (b : Box d) : Saltator.depth b b=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    rw [Saltator.depth,ih]
    simp [Stoneturner.drop,samePair]

theorem single (a : Shallow L D) (t : Ticket (D+1) k p q A B)
    (u : b∈L) (v : c∈L) :
    debit k p q b c≤A*headcount b c+B*(2^d*adj b c) := by
  by_cases z : live b c
  · have r : Saltator.depth b c≤D+1 := by
      by_cases w : b=c
      · rw [w,loop_depth];omega
      exact a b u c v w z
    have l := Nat.mul_le_mul_right (headcount b c) (t _ r)
    rw [Nat.add_mul,Nat.mul_assoc,incident_eq] at l
    exact l
  simp [debit,null_end z]

end Ternary.Whipbird
