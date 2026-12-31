import Ternary.BalancePackingExclude

/-! Independent ternary relabelings on the three coordinates. -/
namespace Ternary.BalanceCommon
open Cycle Lift
set_option maxHeartbeats 8490000
set_option maxRecDepth 8496

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
open BalanceBoth (pack link block linkSigns blockSigns)
def palette (a b c : Hue) (u : Hue) := if u=0 then a else if u=1 then b else c

def Injects (u : Hue → Hue) := ∀ x y, u x=u y → x=y

theorem colors {a b c : Hue} (h : a≠b) (p : a≠c) (q : b≠c) :
    Injects (palette a b c) := by
  intro x y
  rcases Woodjay.letters x with rfl|rfl|rfl <;>
    rcases Woodjay.letters y with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [palette,h,p,q,Ne.symm h,Ne.symm p,Ne.symm q]

theorem preserve {u : Hue → Hue} (a : Injects u) (x y : Hue) :
    decide (u x=u y)=decide (x=y) := by
  by_cases e : x=y
  · simp [e]
  simp [e,show u x≠u y from fun k => e (a _ _ k)]

structure Layout (W : Atlas d) (i j l : Fin d) (p : Six → Six) (A : Profile)
    (u v w : Hue → Hue) : Prop where
  order : BalanceBoth.Lists p
  first : Injects u
  second : Injects v
  last : Injects w
  labels : ∀ s, W (p s) i=u (A s).1 ∧ W (p s) j=v (A s).2.1 ∧ W (p s) l=w (A s).2.2

end Ternary.BalanceCommon
