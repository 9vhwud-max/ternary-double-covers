import Ternary.CrestedlarkLeak

/-! The excess quotation on a split is a nonnegative exit capacity. -/
namespace Ternary.Crestedlark
open Lower Chart
set_option maxHeartbeats 4190000
set_option maxRecDepth 4196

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

def splits (i : Fin d) (b c : Box d) := Stoneturner.drop (axis b i) (axis c i)

theorem resolution (b c : Box d) :
    sumI (fun i => splits i b c)=depth b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Stoneturner.drop b.1 c.1+sumI (fun i => splits i b.2 c.2)=_
    rw [ih]
    rfl

theorem outlet (m : splits i b c=1) : 2*headcount b c≤capacity b c := by
  have v := sumI_ge (fun i => splits i b c) i
  rw [resolution,m] at v
  have e : 2^1 ≤ 2^depth b c := Nat.pow_le_pow_right (by decide) v
  have u := Nat.mul_le_mul_right (headcount b c) e
  rw [incident_eq] at u
  exact u

noncomputable def slack (b c : Box d) := capacity b c-2*headcount b c

theorem out_cost (i : Fin d) (b c : Box d) (p : Bool) :
    splits i b c*offer b c p =
      2*(splits i b c*headcount b c)+
      (if p then splits i b c*slack b c else 0) := by
  have a : splits i b c=0 ∨ splits i b c=1 := by
    unfold splits Stoneturner.drop
    have t : isPair (axis b i)≤1 := by cases axis b i <;> simp [isPair]
    omega
  rcases a with a|a
  · simp [a]
  have v := outlet a
  cases p <;> simp [offer,slack,a]
  omega

end Ternary.Crestedlark
