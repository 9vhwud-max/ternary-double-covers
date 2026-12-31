import Ternary.DawnfinchTables

/-! Divisible terms and the cost of all four queries. -/
namespace Ternary.Dawnfinch
open Cycle Lift
set_option maxHeartbeats 6910000
set_option maxRecDepth 6916

open Rustywing Amberwing
variable {d k : Nat}

theorem multiple (a r : Flag) (s : Side) :
    level r ∣ down a r s := by
  cases a with
  | none =>
    cases r with
    | none => cases s <;> rename_i c <;> revert c <;> decide
    | some t => cases s <;> rename_i c <;> revert t c <;> decide
  | some m =>
    cases r with
    | none => cases s <;> rename_i c <;> revert m c <;> decide
    | some t => cases s <;> rename_i c <;> revert m t c <;> decide

theorem support (a r : Flag) (s : Side) :
    up a r s=0 → down a r s=0 := by
  cases a with
  | none =>
    cases r with
    | none => cases s <;> rename_i c <;> revert c <;> decide
    | some t => cases s <;> rename_i c <;> revert t c <;> decide
  | some m =>
    cases r with
    | none => cases s <;> rename_i c <;> revert m c <;> decide
    | some t => cases s <;> rename_i c <;> revert m t c <;> decide

theorem price (a : Flag) (s : Side) :
    up a none s + up a (some 0) s + up a (some 1) s + up a (some 2) s = 3 := by
  cases a with
  | none => cases s <;> rename_i c <;> revert c <;> decide
  | some m => cases s <;> rename_i c <;> revert m c <;> decide

theorem select (w : Hue → Int) (h : total w=0) (s : Side) :
    dot w s=sign s*w (tag s) := by
  unfold dot total at *
  cases s <;> rename_i a <;> rcases hues a with rfl|rfl|rfl <;>
    simp [Side.hit,sign,tag] <;> omega

end Ternary.Dawnfinch
