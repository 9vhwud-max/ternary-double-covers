import Ternary.SabrewingCriteria

/-! Monotone refinement of a product window. -/
namespace Ternary.Riverchat
open Lower Chart
set_option maxHeartbeats 3830000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Inside (y x : Window d) := ∀ f, mass y f≤mass x f

theorem same_head (u : Cut) (h : Inside y x) : Inside (d:=d+1) (u,y) (u,x) := by
  intro f
  cases u with
  | none => exact Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)
  | some i => exact h _

theorem sub_head {s : Side} {u : Cut} (t : overlap u s=2) (i : Fin 3) (x : Window d) :
    Inside (d:=d+1) (some i,x) (u,x) := by
  have a : u=none := by
    cases s with
    | one j | omitOne j =>
      revert t
      cases u with
      | none => simp
      | some k => revert j k;decide +kernel
  subst u
  intro f
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp only [mass] <;> omega

end Ternary.Riverchat
