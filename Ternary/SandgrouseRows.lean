import Ternary.ForktailPin
import Ternary.DawnCutArrival

/-! Row sums for an exact double cover of an arbitrary part of the cube. -/
namespace Ternary.Sandgrouse
open Lower Chart
set_option maxHeartbeats 4480000
set_option maxRecDepth 4486

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
open CometCore DawnCut
/-- A full cover is a special case, but we need no completion of a partial one. -/
theorem partial_of_full (h : Double L) : Twice L := fun p => .inr (h p)

theorem ceiling (h : Twice L) (p : Point d) : tally L p ≤ 2 := by
  have := h p
  omega

/-- The row of any test box counts twice its trace on the supported points. -/
theorem rows (h : Twice L) (x : Window d) (b : Box d) :
    ∃ n, total L (trace x b) = 2*n ∧ n ≤ vol x b := by
  have r (A : List (Box d)) :
      total A (trace x b) = mass x (fun p => hit b p * tally A p) := by
    induction A with
    | nil =>
      have y := mass_mul x 0 (fun _ => 1)
      simpa [tally] using y.symm
    | cons c A ih =>
      have y (p) : tally (c::A) p = hit c p + tally A p := by simp [tally]
      simp only [y,Nat.mul_add,mass_add,total_cons,ih,trace]
      rfl
  let f (p : Point d) := hit b p * (tally L p / 2)
  have e (p) : hit b p * tally L p = 2*f p := by
    unfold f
    rcases h p with t|t <;> simp [t,Nat.mul_comm]
  have z (p) : f p + (hit b p - f p) = hit b p := by
    unfold f
    rcases h p with t|t <;> simp [t]
  have w := congrArg (mass x) (funext z)
  rw [mass_add,mass_hit] at w
  refine ⟨mass x f,?_,by omega⟩
  rw [r,funext e,mass_mul]

theorem row_even (h : Twice L) (b : Box d) (x : Window d) :
    total L (lit x b)%2=0 := by
  obtain ⟨n,t,_⟩ := rows h x b
  change total L (fun c => trace x b c%2)%2=0
  rw [totalMod,t]
  omega

theorem row_le (h : Twice L) (x : Window d) (b : Box d) :
    total L (trace x b)≤2*vol x b := by
  obtain ⟨n,t,u⟩ := rows h x b
  omega

end Ternary.Sandgrouse
