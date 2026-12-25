import Ternary.RailFrame

/-! Four gaps over a single pure support share one parity budget. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem rotate_ink (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    ink L F i j k=ink L F k i j := by
  rw [ink_flip L F i j k,ink_swap L F i k j]

theorem sources12 (L : List (Box d)) (i j k l : Fin d) :
    sources L i j k l=sources L j i k l := by
  unfold sources count; rw [cube12 i j l,Nat.add_right_comm]

theorem sources23 (L : List (Box d)) (i j k l : Fin d) :
    sources L i j k l=sources L i k j l := by
  unfold sources count; rw [cube12 j k l,Nat.add_comm (total L (cube i j l))]

theorem section_zero (x : count L i j k=0) (y : sources L i j k l=0) :
    sources L i j l k=0 := by
  unfold sources count at *
  rw [cube23 i l k,cube23 j l k]; omega

theorem simple (a : Four i j k l) (z : sources L i j k l=0) :
    ticket L i j k l=2*on (ink L (top i j k l) i j k) := by
  unfold ticket price
  rw [z,ite_eq_left rfl,ink_eq i j k (only_top a z)]

theorem pure_set (h : Double L) (H : Early L) (a : Four i j k l)
    (x : count L i j k=0) (z : sources L i j k l=0) :
    Pure L (top i j k l) l i j k := by
  obtain ⟨t,u,v,w⟩ := dense4 i j k l
  refine ⟨w,fun y => ⟨t.tap_at l y,u.tap_at l y,v.tap_at l y,fun r s q => ?_⟩⟩
  apply H.new_even h a _ r s q y
  intro b hb; rw [frame_eq a]
  simp only [empty_cube x hb,only_top a z b hb,Nat.zero_add]

theorem pure_cost (h : Double L) (H : Early L) (a : Four i j k l)
    (x : count L i j k=0) (z : sources L i j k l=0) :
    3*(ticket L i j k l+ticket L i j l k+ticket L i k l j+ticket L j k l i)
    ≤ 4*quad L i j k l := by
  have t := (pure_set h H a x z).bound
  have e : count L i k j=0 := by unfold count; rw [cube23]; exact x
  have f : count L j k i=0 := by unfold count; rw [cube23,cube12]; exact x
  have p : sources L i k j l=0 := by rw [sources23]; exact z
  have q : sources L j k i l=0 := by rw [sources23,sources12]; exact z
  rw [simple a z, simple a.turn (section_zero x z),
      simple a.flip.turn (section_zero e p),simple a.rot (section_zero f q),
      top34 i j l k,top34 i k l j,top23 i k j l,
      top34 j k l i,top23 j k i l,top12 j i k l,
      rotate_ink L _ i j l,rotate_ink L _ i k l,rotate_ink L _ j k l]
  unfold active4 at t; unfold quad; omega

end Ternary.Rail
