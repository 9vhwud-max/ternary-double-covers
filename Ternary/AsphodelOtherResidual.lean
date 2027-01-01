import Ternary.AsphodelOtherEnds

/-! The other mark omits the destination letter. -/
namespace Ternary.AsphodelOther
open Cycle Lift
set_option maxHeartbeats 15450000
set_option maxRecDepth 15456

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
theorem source_mate (h : Double L) (p : Ray L (child z k t) z i k)
    (hx : axis z k=some x) (sz : b∈units L z) (m : b∈units L (child z k t)) :
    ∃ f, Seats L (child z k t) b f ∧ omission (axis f k)=x := by
  obtain ⟨f,s⟩ := mate _ (show (units L (child z k t)).length=2 from start_point h p) m
  refine ⟨f,s,exchanged h p.ak s (child_axis ..) ?_ (not_start p hx)⟩
  rw [child,child,put_twice,←hx,put_back]
  exact sz

theorem other_gap (h : Double L) (p : Ray L v z i k) (m : b∈units L z)
    (s : Seats L v b f) (n : countAt L (child z i a)=0) : omission (axis f i)≠a :=
  by rw [←p.missing n m]; exact Ne.symm (off_axis h s p.ai)

end Ternary.AsphodelOther
