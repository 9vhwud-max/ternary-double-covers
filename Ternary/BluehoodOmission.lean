import Ternary.BluehoodVisibility

/-! The entry in the changing direction is forced. -/
namespace Ternary.Bluehood
open Lower Chart
set_option maxHeartbeats 5890000
set_option maxRecDepth 5896

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing

theorem outer_pair (h : Double L) (p : Fan L v z i j k a)
    (u : b∈units L (square v i j a t))
    (hi : Clean L [i,k,l] z l) (hj : Clean L [j,k,l] z l) : isPair (axis b l)=1 := by
  obtain ⟨x,hx⟩ := letter (tick_live p.left.ai)
  obtain ⟨y,hy⟩ := letter (tick_live p.right.ai)
  have hv : shares [i,j,k] z (square v i j a t) := by
    intro r hr
    have hs := face_inside v i j a t
    rw [p.left.step.outside r (by simp at hr; grind)]
    exact hs r (by simp at hr ⊢; grind)
  obtain ⟨si,sj⟩ := both_sides p u
  rcases visible h p u hx hy with e|e
  · exact return_pair hj (by simp)
      (fun r hr ne => hv r (by simp at hr ⊢; grind)) (p.left.transverse.trans hx) u si e
  exact return_pair hi (by simp)
    (fun r hr ne => hv r (by simp at hr ⊢; grind)) (p.right.transverse.trans hy) u sj e

theorem reset (p : Fan L v z i j k a) {r : Ink} (hk : axis z k=some r) (t : Ink) :
    child (square v i j a t) k r=square z i j a t := by
  have g : child v k r=z := by
    obtain ⟨_,w,_,_,rfl⟩ := p.left.step
    rw [child_axis] at hk
    rw [Option.some.inj hk]
  unfold Moorhen.square child
  rw [put_comm _ i k _ _ p.left.ik,put_comm _ j k _ _ p.right.ik]
  exact congrArg (fun w => child (child w j t) i a) g

theorem common_omission (h : Double L) (p : Fan L v z i j k a)
    (u : b∈units L (square v i j a t)) {r : Ink} (hk : axis z k=some r) :
    omission (axis b k)=r := by
  apply Classical.byContradiction
  intro ne
  have w := carry_letter u (home_pair h p u) ne
  rw [reset p hk] at w
  obtain ⟨x,hx⟩ := p.left.end_letter
  obtain ⟨y,hy⟩ := p.right.end_letter
  obtain ⟨si,sj⟩ := both_sides p u
  by_cases q : omission (axis b j)=y
  · have ni : omission (axis b i)≠x :=
      (visible h p u (p.left.transverse.symm.trans hx) (p.right.transverse.symm.trans hy)).resolve_right
        (fun n => n q)
    obtain ⟨u',g⟩ := p.right.hole
    have ny : y≠u' := by
      intro e
      rw [child,←e,←hy,put_back] at g
      have := nonempty h p.left.end_tick; omega
    have n := carry_letter (carry_letter w si ni) sj (x:=u') (by rw [q]; exact ny)
    unfold Moorhen.square child at n
    rw [put_twice,put_comm _ j i _ _ p.ij.symm,←hx,put_back,put_twice] at n
    exact vacuum g n
  have n := carry_letter w sj q
  unfold Moorhen.square child at n
  rw [put_comm _ i j _ _ p.ij,put_twice,←hy,put_back] at n
  exact vacuum p.empty n

end Ternary.Bluehood
