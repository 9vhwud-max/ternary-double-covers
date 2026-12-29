import Ternary.VelvetwingLinear

/-! Every nonzero mark parity has weight at least two to the dimension. -/
namespace Ternary.Velvetwing
open Lower Chart
set_option maxHeartbeats 4380000
set_option maxRecDepth 4386

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
def massOdd (f : Window d → Nat) := census 1 1 (fun y => f y%2)

theorem twice (f g : Cut → Nat) (k : Nat) (e : quad f%2=0)
    (w : f u%2=1) (v : ∀ l, f l%2=1 → k≤g l) : 2*k≤quad g := by
  have a := v none
  have b := v (some 0)
  have c := v (some 1)
  have t := v (some 2)
  unfold quad at *
  have z : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => exact .inl rfl
    | some i => clear w;revert i;decide
  rcases z with z|z|z|z <;> rw [z] at w <;> omega

theorem minimal {f : Window d → Nat} (t : Linear f) (v : f x%2=1) : 2^d≤massOdd f := by
  induction d with
  | zero =>
    cases x
    exact Nat.le_of_eq v.symm
  | succ d ih =>
    obtain ⟨u,x⟩ := x
    rw [Linear] at t
    have h := twice (fun l => f (l,x)) (fun l => massOdd (fun y => f (l,y))) (2^d)
      (t.1 x) v (fun l z => ih (t.2 l) z)
    rw [Nat.pow_succ,Nat.mul_comm]
    unfold massOdd
    rw [census]
    simpa only [quad,massOdd,Nat.one_mul,census_add] using h

end Ternary.Velvetwing
