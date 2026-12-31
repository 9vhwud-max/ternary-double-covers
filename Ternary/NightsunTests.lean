import Ternary.NightsunLinks

/-! Simultaneous sum and difference tests on suffixes. -/
namespace Ternary.Nightsun
open Cycle Lift
set_option maxHeartbeats 6940000
set_option maxRecDepth 6946

open Rustywing Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay

def product (f : Flag → Flag → Side → Nat) :
    {n : Nat} → Chart n → Chart n → Box n → Nat
  | 0,_,_,_ => 1
  | _+1,A,r,b => f A.1 r.1 b.1*product f A.2 r.2 b.2

def scale : {n : Nat} → Chart n → Nat
  | 0,_ => 1
  | _+1,r => level r.1*scale r.2

def EvenTest (A r : Chart d) (P : Family d) :=
  ∃ V : Point d → Int, mass V=2*(scale r : Int) ∧
    ∀ b, P b → act V b=(product up A r b : Int)+product down A r b

def OddTest (A r : Chart d) (R : Marked d) :=
  ∃ w : Hue → Point d → Int, Balanced w ∧
    ∀ i b, R i b → act (w i) b=(product up A r b : Int)-product down A r b

theorem unit (A r : Chart 0) (P : Family 0) : EvenTest A r P :=
  ⟨fun _ => 2,rfl,fun _ _ => rfl⟩

theorem neutral (A r : Chart 0) (R : Marked 0) : OddTest A r R :=
  ⟨fun _ _ => 0,fun _ => rfl,fun _ _ _ => rfl⟩

theorem factor (r : Chart d) : 0<scale r := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [scale]
    exact Nat.mul_pos (by cases r.1 <;> simp [level]) (ih r.2)

end Ternary.Nightsun
