import Ternary.BalanceSplitCore

/-! Unused bits may carry arbitrary balanced labels. -/
namespace Ternary.BalanceWeight
open Cycle Lift
set_option maxHeartbeats 8140000
set_option maxRecDepth 8146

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
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
def mix {α : Type} (E : Bits d) (x y : Fin d → α) :=
  fun i => if E i then x i else y i

def freeze (W : Atlas d) (E : Bits d) : Atlas d :=
  fun s i => if E i then BalanceLock.witness s 0 else W s i

def faces (W : Atlas d) (g : Tables d) (E : Bits d) (x : Colors d) : Tables d :=
  fun s y => g s (mix E (observe (W s) x) y)

def Outside (W : Atlas d) (E : Bits d) :=
  ∀ i, E i=false → Twice (fun s => W s i)

theorem balanced {W : Atlas d} {E : Bits d} (v : Outside W E) :
    Balanced (freeze W E) := by
  intro i
  cases e : E i
  · simpa only [freeze,e,Bool.false_eq_true,ite_false] using v i e
  simp only [freeze,e,ite_true]
  exact BalanceLock.balanced 0

theorem aligned (W : Atlas d) (E : Bits d) (x z : Colors d) (s : Six) :
    mix E (observe (W s) x) (observe (freeze W E s) z)=
      observe (W s) (mix E x z) := by
  funext i
  cases p : E i <;> simp [mix,observe,freeze,p]

end Ternary.BalanceWeight
