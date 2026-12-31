import Ternary.AmberwingLabels

/-! Complementary integral weights at open and frozen coordinates. -/
namespace Ternary.Dawnfinch
open Cycle Lift
set_option maxHeartbeats 6910000
set_option maxRecDepth 6916

open Rustywing Amberwing
variable {d k : Nat}

/-- An axis is either unrestricted or comes with a missing tag. -/
abbrev Flag := Option Hue
abbrev Chart (n : Nat) := Word Flag n

def valid (a : Flag) (s : Side) : Prop := a ≠ some (tag s)

def sign : Side → Int
  | .one _ => 1
  | .omitOne _ => -1

def level : Flag → Nat
  | none => 3
  | some _ => 1

def switch : Flag → Flag → Int
  | none,none => 1
  | _,_ => 0

def up : Flag → Flag → Side → Nat
  | none,none,.one _ => 2
  | none,none,.omitOne _ => 1
  | none,some i,s => s.hit i
  | some m,none,s => 3 * (1-s.hit m)
  | some m,some _,s => s.hit m

def down : Flag → Flag → Side → Nat
  | none,none,.one _ => 0
  | none,none,.omitOne _ => 3
  | a,r,s => up a r s

def dot (w : Hue → Int) (s : Side) : Int :=
  w 0 * (s.hit 0 : Int) + w 1 * (s.hit 1 : Int) + w 2 * (s.hit 2 : Int)

def total (w : Hue → Int) : Int := w 0 + w 1 + w 2

def middle : Flag → Flag → Hue → Int
  | none,none,_ => 1
  | none,some t,i => if t=i then 1 else 0
  | some m,none,i => if m=i then -3 else 3
  | some m,some _,i => if m=i then 1 else 0

theorem middle_mass (a r : Flag) : total (middle a r) = (level r : Int) := by
  cases a with
  | none =>
    cases r with
    | none => rfl
    | some t => revert t; decide
  | some m =>
    cases r with
    | none => revert m; decide
    | some t => revert m t; decide

theorem side_values (a r : Flag) (s : Side) (v : valid a s) :
    (up a r s : Int)=dot (middle a r) s+switch a r*sign s ∧
    (down a r s : Int)=dot (middle a r) s-switch a r*sign s := by
  unfold valid at v
  cases a with
  | none =>
    cases r with
    | none => cases s <;> rename_i c <;> revert c <;> decide
    | some t => cases s <;> rename_i c <;> revert t c <;> decide
  | some m =>
    cases r with
    | none => cases s <;> rename_i c <;> revert m c <;> decide
    | some t => cases s <;> rename_i c <;> revert m t c <;> decide

end Ternary.Dawnfinch
