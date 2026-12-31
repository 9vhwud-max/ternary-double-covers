import Ternary.EmberjayMeasure

/-! Evaluation on arbitrary exact occurrence lists. -/
namespace Ternary.Emberjay
open Cycle Lift
set_option maxHeartbeats 6920000
set_option maxRecDepth 6926

open Rustywing Amberwing Dawnfinch
variable {d k : Nat}

theorem linear (w v : Point d → Int) (a c : Int) (b : Box d) :
    act (fun x => a*w x+c*v x) b=a*act w b+c*act v b := by
  unfold act
  rw [←scalar,←scalar,←add]
  apply congrArg mass
  funext x
  grind

theorem count (w : Point d → Int) (L : List (Box d)) :
    (L.map (act w)).sum=mass (fun x => w x*(tally L x : Int)) := by
  induction L with
  | nil => simp only [tally,List.map_nil,List.sum_nil,Int.natCast_zero,Int.mul_zero,zero]
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,ih,act,←add]
    apply congrArg mass
    funext x
    simp only [tally,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add]

theorem constant (w : Point d → Int) {L : List (Box d)}
    (h : ∀ x, tally L x=k) : (L.map (act w)).sum=k*mass w := by
  rw [count,←scalar]
  apply congrArg mass
  funext x
  rw [h,Int.mul_comm]

end Ternary.Emberjay
