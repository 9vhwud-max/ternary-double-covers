import Ternary.RailPlain

/-! Three gaps adjacent to an occupied transversal share one parity budget. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem both_thick (f : Thick F i) (g : Thick G i) :
    Thick (fun b => F b+G b) i := by
  intro b e; dsimp only at e
  by_cases a : F b=0
  · exact g b (by omega)
  · exact f b a

theorem mixed_set (h : Double L) (H : Early L) (a : Four i j k l)
    (x : FiveWay L (cube i j k) i j k) (z : sources L i j k l=0) :
    Fan L (cube i j k) (top i j k l) l i j k := by
  obtain ⟨t,u,v,w⟩ := dense4 i j k l
  refine ⟨x,cube_narrow a,w,fun y => ⟨(both_thick x.a t).tap_at l y,
    (both_thick x.b u).tap_at l y,(both_thick x.c v).tap_at l y,fun r s q => ?_⟩⟩
  unfold layer
  apply H.new_even h a _ r s q y
  intro b hb; rw [frame_eq a]; simp only [only_top a z b hb]

theorem one_face (a : Four i j k l) (x : FiveWay L (cube i j k) i j k)
    (z : sources L i j k l=0) :
    ticket L i j l k=Godwit.bill (score L (cube i j k) (top i j k l) l i j) := by
  have c : count L i j k=5 := x.size
  have p : sources L i j l k≠0 := by unfold sources; omega
  have e : ∀ b ∈ L, late i j l k b=cube i j k b+top i j k l b := by
    intro b hb
    have s : count L i k l=0 := by unfold sources at z; omega
    have t : count L j k l=0 := by unfold sources at z; omega
    rw [late_eq a.turn,top34 i j l k,cube23 i l k,cube23 j l k]
    simp only [empty_cube s hb,empty_cube t hb,Nat.add_zero]
  unfold ticket price
  rw [ite_eq_right p,ink_eq i j l e,rotate_ink]; rfl

theorem mixed_cost (h : Double L) (H : Early L) (a : Four i j k l)
    (x : FiveWay L (cube i j k) i j k) (z : sources L i j k l=0) :
    4*(ticket L i j l k+ticket L i k l j+ticket L j k l i) ≤ 5*quad L i j k l := by
  have p : sources L i k j l=0 := by rw [sources23]; exact z
  have q : sources L j k i l=0 := by rw [sources23,sources12]; exact z
  have e : FiveWay L (cube i k j) i k j := by rw [cube23]; exact x.flip
  have f : FiveWay L (cube j k i) j k i := by rw [cube23,cube12]; exact x.roll
  rw [one_face a x z,one_face a.flip e p,one_face a.swap.flip f q,
      top23 i k j l,top23 j k i l,top12 j i k l,
      cube23 i k j,cube23 j k i,cube12 j i k]
  exact (mixed_set h H a x z).bound

end Ternary.Rail
