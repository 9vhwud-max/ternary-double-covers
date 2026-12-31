import Ternary.TagProjectionTables

/-! Sums supported on one, two or three slots. -/
namespace Ternary.TagProjection
open Cycle Lift
set_option maxHeartbeats 7770000
set_option maxRecDepth 7776

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}

theorem single (t : Six) (m : Int) : int6 (fun i => if i=t then m else 0)=m := by
  rcases six_cases t with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [int6]

theorem plus (f g : Six → Int) :
    int6 (fun i => f i+g i)=int6 f+int6 g := by simp only [int6];omega

theorem two {i j : Six} (p : i≠j) (f : Six → Int)
    (z : ∀ t, t≠i → t≠j → f t=0) : int6 f=f i+f j := by
  have h : f=fun t => (if t=i then f i else 0)+(if t=j then f j else 0) := by
    funext t
    by_cases a : t=i
    · subst t; simp [p]
    by_cases b : t=j
    · subst t; simp [a]
    simp [a,b,z _ a b]
  exact (congrArg int6 h).trans (by rw [plus,single,single])

theorem three {i j k : Six} (p : i≠j) (q : i≠k) (r : j≠k) (f : Six → Int)
    (z : ∀ t, t≠i → t≠j → t≠k → f t=0) : int6 f=f i+f j+f k := by
  let g (t : Six) := if t=k then 0 else f t
  have e : f=fun t => g t+(if t=k then f k else 0) := by
    funext t
    by_cases a : t=k <;> simp [g,a]
  have m := two p g (by
    intro t a b
    by_cases c : t=k
    · simp [g,c]
    simp [g,c,z t a b c])
  exact (congrArg int6 e).trans (by rw [plus,m,single]; simp [g,q,r])

end Ternary.TagProjection
