import Ternary.TraceEdgeFree

/-! Replacing a nonbinary coordinate gives two smaller words. -/
namespace Ternary.TraceCode
open Cycle Lift
set_option maxHeartbeats 10400000
set_option maxRecDepth 10406

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
open TraceRing (Binary inside)
noncomputable def weight (x : Pt n) := TraceTurn.count fun i => x i=2

theorem lower (k : x t=2) (c : a≠2) :
    weight (TraceLine.set x t a)<weight x := by
  unfold weight
  refine TraceTurn.strict (t:=t) ?_ ?_ k
  · intro i e
    by_cases h : i=t
    · subst i; exact k
    rw [there h] at e
    exact e
  rw [here]; exact c

theorem split (p : Even F) (k : x t=2) :
    F x=(F (TraceLine.set x t 0) ^^ F (TraceLine.set x t 1)) := by
  have h : TraceLine.set x t 2=x := by
    simpa only [k] using TraceLine.stay x t
  have e := p x t
  rw [h] at e
  exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide) _ _ e

end Ternary.TraceCode
