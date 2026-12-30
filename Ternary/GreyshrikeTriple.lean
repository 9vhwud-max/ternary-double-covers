import Ternary.GreyshrikeProduct

/-! Tally and size of a product partition. -/
namespace Ternary.Greyshrike
open Cycle Lift
set_option maxHeartbeats 6370000
set_option maxRecDepth 6376

variable {α β γ δ ε : Type} {d t : Nat}

theorem box_map (p : α → Box t) (q : β → Box d)
    (A : List α) (L R : List β) :
    (grid A L R).map (fun z => trio (p z.1) (q z.2.1) (q z.2.2)) =
    cube (A.map p) (L.map q) (R.map q) := grid_map p q trio A L R

theorem triple_cover (p : α → Box t) (q : β → Box d)
    (A : List α) (L : List β) (u : ∀ x, tally (A.map p) x = 1)
    (v : ∀ x, tally (L.map q) x = 1) (x : Point (d+d+t)) :
    tally ((grid A L L).map (fun z => trio (p z.1) (q z.2.1) (q z.2.2))) x = 1 := by
  rw [box_map,cube_tally,u,v,v]

theorem width (A : List α) (L : List β) (a : A.length=2^t) (b : L.length=2^d) :
    (grid A L L).length=2^(d+d+t) := by
  rw [grid_length,a,b,Nat.pow_add,Nat.pow_add,Nat.mul_comm]

end Ternary.Greyshrike
