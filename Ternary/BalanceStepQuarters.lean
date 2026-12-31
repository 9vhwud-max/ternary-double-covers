import Ternary.BalanceCoreOpposites

/-! Integer-valued quadratic tables have quarter-integral mean. -/
namespace Ternary.BalanceStep
open Cycle Lift
set_option maxHeartbeats 8080000
set_option maxRecDepth 8086

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagMass (total)
open TagJoint (flip)
open TagAngle (Quad Linear)
open TagObstruction (Pattern)
open Bronzejay (Balanced)
open BalanceCore (part spanCost same_sum smaller)
theorem twice (f : Bits d → Nat) : area (spanCost f)=2*area f := by
  unfold spanCost TagJoint.flip
  rw [Marshjay.add,translate]
  omega

theorem compare {f : Bits (d+1) → Nat} (h : Quad f) (x : Bits d) :
    2*area (part f true)+2^d*spanCost (part f false) x=
    2*area (part f false)+2^d*spanCost (part f true) x := by
  have e := congrArg (area (n:=d)) (funext (fun y => same_sum h y x))
  rw [Marshjay.add,Marshjay.add,twice,twice,Marshjay.const,Marshjay.const] at e
  exact e

theorem quarters {f : Bits d → Nat} (h : Quad f) :
    ∃ k : Nat, 4*area f=2^d*k := by
  induction d with
  | zero => exact ⟨_,(Nat.one_mul _).symm⟩
  | succ d ih =>
    obtain ⟨n,e⟩ := ih (smaller h false)
    let x : Bits d := fun _ => false
    have c := compare h x
    refine ⟨n+spanCost (part f true) x-spanCost (part f false) x,?_⟩
    have a : area f=area (part f false)+area (part f true) := by rw [area]; rfl
    rw [a,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc 2 (2^d),
      Nat.mul_sub,Nat.mul_add (2^d) n,←e]
    omega

end Ternary.BalanceStep
