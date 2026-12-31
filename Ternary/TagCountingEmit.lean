import Ternary.TagGeometryExclude
import Ternary.Dimensions

/-! Turn a binary table back into a list with its original axis tags. -/
namespace Ternary.TagCounting
open Cycle Lift
set_option maxHeartbeats 7910000
set_option maxRecDepth 7916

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
def atom : Box 0 := ()

/-- Realize a nonnegative integral table by a single tagged family of boxes. -/
def emit : {d : Nat} → Colors d → (Bits d → Nat) → List (Box d)
  | 0,_,f => List.replicate (α:=Box 0) (f (fun _ => false)) atom
  | _+1,w,f =>
    front (.omitOne (w 0)) (emit (cut w) (fun x => f (grow false x))) ++
    front (.one (w 0)) (emit (cut w) (fun x => f (grow true x)))

theorem cost (w : Colors d) (f : Bits d → Nat) : (emit w f).length=area f := by
  induction d with
  | zero => simp only [emit,List.length_replicate,area]
  | succ d ih => simp only [emit,List.length_append,len_front,ih,area]

theorem zero_count (n : Nat) : tally (d:=0) (List.replicate (α:=Box 0) n atom) ()=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 1+tally (d:=0) (List.replicate (α:=Box 0) n atom) ()=n+1
    omega

theorem works (w : Colors d) (f : Bits d → Nat) (x : Colors d) :
    tally (emit w f) (Snowjay.input x)=f (observe w x) := by
  induction d with
  | zero =>
    have a : observe w x=fun _ => false := funext fun i => Fin.elim0 i
    rw [a,emit,Snowjay.input,zero_count]
  | succ d ih =>
    have a : grow (decide (x 0=w 0)) (observe (cut w) (cut x))=observe w x :=
      restore (observe w x)
    rw [emit,count_join,count_front,count_front,Snowjay.input]
    simp only [ih,Side.hit]
    by_cases e : x 0=w 0 <;> simp [e] at a ⊢ <;> rw [a]

end Ternary.TagCounting
