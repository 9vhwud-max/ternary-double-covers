import Ternary.Jade

/-! A uniform quantitative alternative for a non-sparse ordinary list.
It does not require an exponential-in-d estimate to have kicked in. -/
namespace Ternary.Jade
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip JadeSlice
set_option maxHeartbeats 3700000
variable {d : Nat} {A M W : List (Box (d+3))}

private theorem squareVar (q s t n g d : Nat) :
    2*t*(n+g*d)*q+8*g*(n+g*d)*s ≤
    t*t*(q*q)+8*g*t*(s*q)+16*g*g*(s*s)+(n+g*d)*(n+g*d) := by
  have sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
    rcases Nat.le_total a b with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  have := sq (t*q+4*g*s) (n+g*d)
  grind

private theorem algebra (d n t z s v w U : Nat) (p : 0<t)
    (a : 2*(3*t)*(3*n+z*d)*(t*n)+8*z*(3*n+z*d)*s ≤
        3*t*(3*t)*U+8*z*(3*t)*w+16*z*z*v+(3*n+z*d)*((3*n+z*d)*(t*t)))
    (b : 4*w+d*z*t ≤ d*t*n)
    (u : 4*s=d*(t*t)) (r : 16*v=d*(d+3)*(t*t)) :
    3*n*n+d*z*z ≤ 3*U := by
  have := Nat.mul_le_mul_left (6*z*t) b
  have := congrArg (fun y => 2*z*(3*n+z*d)*y) u
  have := congrArg (fun y => z*z*y) r
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<3) (Nat.mul_pos p p))
  grind

theorem dispersion {z : Nat} (l : 3*d*W.length+d*z ≤ 2*massTail W) :
    3*W.length*W.length+d*z*z ≤ 3*overlapMass W [] := by
  have p : 4*census 1 1 (fun x => stars x*qty W [] x)+d*z*2^d ≤ d*2^d*W.length := by
    have a := tailMoment W
    have := Nat.mul_le_mul_left (2^d) l
    simp only [qty,data,marked,total_nil,Nat.add_zero] at a ⊢
    grind
  have a := census_mono 1 1 (fun x => squareVar (qty W [] x) (stars x) (3*2^d)
    (3*W.length) z d)
  simp only [census_add,census_mul,census_const,quantity,doubleCount,show 1+3*1=4 by rfl,
    List.length_nil,Nat.add_zero] at a
  have u := (moments d).1
  have r := (moments d).2
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a u r
  rw [←Nat.mul_assoc z d (2^d*2^d),←Nat.mul_assoc 3 W.length (2^d*2^d),←Nat.add_mul] at a
  exact algebra _ _ _ _ _ _ _ _ (Nat.two_pow_pos d) a p u r

theorem alternative (lo : Floor (d+2)) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=8*2^d) (dp : 0 < d)
    (u z : Nat) (cost : d*z+2*u*A.length ≤ 3*d*g+d*A.length) :
    6*(A.length+M.length)^2 + 2^u*A.length ≤ 6*overlapMass A M ∨
    3*M.length*M.length+d*z*z ≤ 3*overlapMass A M := by
  rcases Nat.lt_or_ge (weight A) (2^u*A.length) with b|b
  · have t : Peel M M [] [] := ⟨by simp,by simp⟩
    have c := under u b
    have m := shift lo h e t (automatic h) (z:=z) (by
      rw [Nat.mul_assoc 2 u] at cost;simp only [List.length_nil,Nat.add_zero];omega)
    exact Or.inr (Nat.le_trans (dispersion m) (Nat.mul_le_mul_left 3 (t.bounds (A:=A)).2))
  have j := pointGap h e
  have p := variance lo h e
  have := Nat.mul_le_mul_right g (Nat.mul_le_mul_right g dp)
  rw [Nat.pow_two] at j ⊢
  left
  grind

private theorem denseCore (n s m t v U k d z : Nat) (kp : 0 < k) (small : v ≤ t)
    (cost : n ≤ 8*t) (size : 8*t ≤ k*s) (big : 13*k*k ≤ d) (half : s ≤ 2*z)
    (alt : 6*n^2 + v*s ≤ 6*U ∨ 3*m*m+d*z*z ≤ 3*U) :
    k*n^2+v*t ≤ k*U := by
  rcases alt with a|a
  · have := Nat.mul_le_mul_left k a
    have := Nat.mul_le_mul_left v size
    grind
  have c : 4*t ≤ k*z := by have := Nat.mul_le_mul_left k half;grind
  have := Nat.mul_le_mul c c
  have := Nat.mul_le_mul_right (z*z) big
  have := Nat.mul_le_mul cost cost
  have := Nat.mul_le_mul_right t small
  have y : n^2+v*t ≤ U := by grind
  have := Nat.mul_le_mul_left k y
  have := Nat.mul_le_mul_right (v*t) kp
  grind

/-- Uniform in the gap, with an explicit polynomial dimension threshold. -/
theorem dense (lo : Floor (d+2)) (h : Mixed A M) (lt : A.length+M.length < 8*2^d)
    (k : Nat) (pos : 0 < k) (size : 8*2^d ≤ k*A.length) (big : 13*k*k ≤ d) :
    k*(A.length+M.length)^2+2^(d/4)*2^d ≤ k*overlapMass A M := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0<13) pos) pos
  have q := alternative lo h e.symm (by omega) (d/4) ((A.length+1)/2) (by
    have := Nat.mul_le_mul_left d (show 2*((A.length+1)/2) ≤ A.length+6*g by omega)
    have := Nat.mul_le_mul_right A.length (show 4*(d/4) ≤ d by omega)
    grind)
  exact denseCore _ _ _ _ _ _ _ _ _ pos (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_of_lt lt) size big (by omega) q

theorem denseFloor (lo : Floor (d+2)) (h : Mixed A M)
    (k : Nat) (pos : 0 < k) (size : 8*2^d ≤ k*A.length) (big : 13*k*k ≤ d)
    (near : k*overlapMass A M < k*(A.length+M.length)^2+2^(d/4)*2^d) :
    8*2^d ≤ A.length+M.length :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (dense lo h lt k pos size big) near

end Ternary.Jade
