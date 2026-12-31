import Ternary.BalanceLockThreeHalves

/-! Three pair sides attain the improved factor. -/
namespace Ternary.BalanceLock
open Cycle Lift
set_option maxHeartbeats 8120000
set_option maxRecDepth 8126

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
open Sandjay (along)
open BalanceCube (square)
/-- The normalized constant cannot be increased: in one dimension take three pair sides. -/
def witness : Atlas 1 := fun s _ => if s.val<2 then 0 else if s.val<4 then 1 else 2

theorem balanced : Balanced witness := by
  intro i a
  rcases Woodjay.letters a with rfl|rfl|rfl
  · exact ⟨0,1,by decide,rfl,rfl⟩
  · exact ⟨2,3,by decide,rfl,rfl⟩
  exact ⟨4,5,by decide,rfl,rfl⟩

def witnessBill : Tables 1 := fun s y => if s.val%2=0 ∧ y 0=false then 1 else 0

theorem attainment : Exact witness witnessBill ∧ 2*bill witnessBill=3*2^1 := by
  constructor
  · intro x
    have p := Woodjay.letters (x 0)
    rcases p with p|p|p <;> simp [sum6,witnessBill,observe,witness,p] <;> decide
  decide

end Ternary.BalanceLock
