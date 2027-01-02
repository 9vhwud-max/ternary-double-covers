import Ternary.HyacinthIdentityStep

/-! Natural-valued testing of a degree profile. -/
namespace Ternary.HyacinthProfile
open Cycle Lift
set_option maxHeartbeats 18310000
set_option maxRecDepth 18316

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
def Additive (T : (Nat → Nat) → Nat) : Prop :=
  ∀ (c k : Nat) (f g : Nat → Nat),
  T (fun d => c*f d+k*g d) = c*T f+k*T g

theorem vanishes (t : Additive T) : T (fun _ => 0)=0 := by
  simpa using t 0 0 (fun _ => 0) (fun _ => 0)

theorem empty (t : Additive T) (q : Nat) :
    T (debit 0)=0 ∧ T (credit q 0)=0 := by
  rw [show debit 0=(fun _ => 0) from funext fun d => (base q d).1,
    show credit q 0=(fun _ => 0) from funext fun d => (base q d).2]
  exact ⟨vanishes t,vanishes t⟩

end Ternary.HyacinthProfile
