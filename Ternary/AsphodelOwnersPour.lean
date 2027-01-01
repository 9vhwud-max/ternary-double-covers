import Ternary.AsphodelSquareMoves

/-! Four occurrences on disjoint exposed rows cannot all reach a light site. -/
namespace Ternary.AsphodelOwners
open Cycle Lift
set_option maxHeartbeats 15480000
set_option maxRecDepth 15486

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
theorem pour (hn : countAt L v=2) (hw : countAt L w=2)
    (dj : ∀ b∈units L v, b∉units L w)
    (a0 : ∀ b∈units L v, b∈units L c)
    (a1 : ∀ b∈units L w, b∈units L c) : 4 ≤ countAt L c := by
  have t (b) (hb : b∈L) : mark b v+mark b w ≤ mark b c := by
    by_cases hv : vol v b=1
    · have p := recorded hb hv
      have e : vol w b≠1 := fun d => dj b p (recorded hb d)
      rw [at_mark (a0 b p)]
      simp [mark,hv,e]
    by_cases hz : vol w b=1
    · rw [at_mark (a1 b (recorded hb hz))]
      simp [mark,hv,hz]
    simp [mark,hv,hz]
  have k := total_le L _ _ t
  rw [total_plus,count_marks,count_marks,count_marks,hn,hw] at k
  exact k

end Ternary.AsphodelOwners
