import Ternary.GodwitThin

/-! A fivefold triple and a full sixfold sheet share at most one occurrence under simultaneous saturation. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

variable {P : Box d → Nat}

structure Blend (L : List (Box d)) (F G P : Box d → Nat) (i j k : Fin d) : Prop where
  old : FiveWay L F i j k
  left : Rich L G i j k
  right : Rich L P i j k
  six : total L G=6
  x : EqPanel L F G P i j
  y : EqPanel L F G P i k
  z : EqPanel L F G P j k

theorem Blend.swap (H : Blend L F G P i j k) : Blend L F G P j i k :=
  ⟨H.old.swap,H.left.swap,H.right.swap,H.six,H.x.swap,H.z,H.y⟩

theorem Blend.flip (H : Blend L F G P i j k) : Blend L F G P i k j :=
  ⟨H.old.flip,H.left.flip,H.right.flip,H.six,H.y,H.x,H.z.swap⟩

theorem Blend.roll (H : Blend L F G P i j k) : Blend L F G P j k i := H.swap.flip

theorem Blend.disjoint (H : Blend L F G P i j k) (e : freqAt L F i v=2)
    (f : freqAt L F j w=2) (h : b ∈ L) (r : F b≠0) (s : G b≠0) :
    touch b i v=0 := by
  obtain ⟨u,p⟩ := H.old.flip.toSheet.hole e
  have a : dots2 L F j k w=0 := by
    have := H.old.roll.toSheet.call (v:=w)
    omega
  have c := H.old.shared e f p
  have m := missing_corner H.old.roll H.left.roll H.right.roll H.z a c
  rcases hit_bit b i v with g|g
  · exact g
  exact False.elim (H.left.roll.avoid H.six m h s
    (zero_at (H.old.cross_zero e f) h r g) (zero_at p h r g))

theorem Blend.bound (H : Blend L F G P i j k) (x : thin L F i) (y : thin L F j) :
    total L (fun b => min (F b) (G b)) ≤ 1 := by
  obtain ⟨v,e⟩ := x
  obtain ⟨w,f⟩ := y
  have t : total L (fun b => min (F b) (G b)) + freqAt L F i v + freqAt L F j w ≤
      total L F + face L F i j v w := by
    unfold freqAt face
    rw [← total_plus,← total_plus,← total_plus]
    apply total_le; intro b hb
    by_cases p : F b=0
    · simp [p]
    by_cases q : G b=0
    · rcases hit_bit b i v with r|r <;> rcases hit_bit b j w with s|s <;>
        simp only [q,Nat.min_zero,r,s,Nat.mul_zero,Nat.mul_one] <;> omega
    simp only [H.disjoint e f hb p q,H.swap.disjoint f e hb p q,Nat.mul_zero,Nat.add_zero]
    exact Nat.min_le_left _ _
  rw [e,f,H.old.size,H.old.cross_zero e f] at t
  omega

theorem Blend.intersection (H : Blend L F G P i j k) :
    total L (fun b => min (F b) (G b)) ≤ 1 := by
  rcases H.old.thin_pair with x|y
  · rcases H.old.roll.thin_pair with y|z
    · exact H.bound x y
    · exact H.flip.bound x z
  · rcases H.old.flip.thin_pair with x|z
    · exact H.bound x y
    · exact H.roll.bound y z

end Ternary.Godwit
