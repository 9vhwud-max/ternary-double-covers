import Ternary.OlivewingFan

/-! The source row cannot hide a mark from both lines. -/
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

theorem both_sides (p : Fan L v z i j k a) (u : b∈units L (square v i j a t)) :
    isPair (axis b i)=1 ∧ isPair (axis b j)=1 :=
  ⟨clean_pair (p.face.1 i (by simp)) (by simp) (face_inside v i j a t) u,
   clean_pair (p.face.1 j (by simp)) (by simp) (face_inside v i j a t) u⟩

/-- There is no contributing occurrence hidden from both central lines. -/
theorem visible (h : Double L) (p : Fan L v z i j k a)
    (u : b∈units L (square v i j a t)) (hi : axis v i=some x) (hj : axis v j=some y) :
    omission (axis b i)≠x ∨ omission (axis b j)≠y := by
  by_cases ei : omission (axis b i)=x
  · refine .inr ?_
    intro ej
    obtain ⟨w,r,ni,nj,e⟩ := puncture h p.ij p.face p.left.ai p.right.ai
    rw [hi] at ni; rw [hj] at nj
    obtain ⟨si,sj⟩ := both_sides p u
    have m := carry_letter u si (x:=w)
      (by rw [ei]; exact fun q => ni (by rw [q]))
    have n := carry_letter m sj (x:=r)
      (by rw [ej]; exact fun q => nj (by rw [q]))
    have q : child (child (square v i j a t) i w) j r=square v i j w r := by
      unfold Moorhen.square child
      rw [put_twice,put_comm _ i j _ _ p.ij,put_twice]
    rw [q] at n
    exact vacuum e n
  exact .inl ei

theorem home_pair (h : Double L) (p : Fan L v z i j k a)
    (u : b∈units L (square v i j a t)) : isPair (axis b k)=1 := by
  obtain ⟨x,hx⟩ := letter (tick_live p.left.ai)
  obtain ⟨y,hy⟩ := letter (tick_live p.right.ai)
  have hv := face_inside v i j a t
  obtain ⟨si,sj⟩ := both_sides p u
  rcases visible h p u hx hy with e|e
  · exact return_pair (p.right.firm.1 k (by simp)) (by simp)
      (fun r hr ne => hv r (by simp at hr ⊢; grind)) hx u si e
  exact return_pair (p.left.firm.1 k (by simp)) (by simp)
    (fun r hr ne => hv r (by simp at hr ⊢; grind)) hy u sj e

end Ternary.Bluehood
