import Ternary.RigidDefs

/-! Low-width restrictions obtained from counting pair supports of the
three coordinate slices. This is a Presburger proof, not an oracle. -/
namespace Ternary.Support

/-- In a plane with only six boxes, each one-axis support occurs zero
or three times. -/
private theorem row2 {a b c d : Nat}
    (h : ok2 ((a,b),(c,d))) :
    a%2 = 0 ∧ 6 ≤ a+b+c+d ∧
    (a+b+c+d = 6 → (b = 0 ∨ b = 3) ∧ (c = 0 ∨ c = 3)) ∧
    (a = 2 → (b+c)%2 = 0) ∧ (b+c = 0 → a ≤ 5 → a = 2) := by
  change a + 2*b + 2*c + 4*d = 18 ∧ 6 ≤ a+b+c+d ∧ (a = 0 → b ≠ 1 ∧ c ≠ 1) at h
  obtain ⟨vol,wd,par⟩ := h
  refine ⟨?_,wd,?_,?_,?_⟩
  · clear par wd
    omega
  · intro eq
    have shape : (a = 0 ∧ b+c = 3) ∨ (a = 2 ∧ b+c = 0) := by omega
    rcases shape with ⟨ha, hc⟩|⟨ha,hc⟩
    · specialize par ha
      omega
    · omega
  · rintro rfl
    omega
  · intro hs ha
    omega

def line (a b c d e f g h : Nat) : Prop :=
  18 ≤ a + 2*b + (c+2*d) + (e+2*f) + (g+2*h) ∧
  (a=0 → b≠1) ∧
  (a + 2*b + (c+2*d) + (e+2*f) + (g+2*h) = 18 →
    (c+2*d)%3 = 0 ∧ (e+2*f)%3 = 0) ∧
  (a=0 → b=3 → c=0 → e=0 → d+f≠1) ∧
  (a=0 → b=5 → c=0 → e=0 → d+f≠0)

private theorem triples {x y z t : Nat} (hx : x=0 ∨ x=3) (hy : y=0 ∨ y=3)
    (hz : z=0 ∨ z=3) (h : x+y+z=t) : t%3=0 := by omega

private theorem small_even {x y z : Nat} (h : bound 0 3 x y z)
    (hx : x%2=0) (hy : y%2=0) (hz : z%2=0) : x=2 ∧ y=2 ∧ z=2 := by
  unfold bound at h
  have : x≤2 := by omega
  have : y≤2 := by omega
  have : z≤2 := by omega
  omega

private theorem slice_equal {x y z : Nat} (hx : 6 ≤ x) (hy : 6 ≤ y) (hz : 6 ≤ z)
    (h : x+y+z=18) : x=6 ∧ y=6 ∧ z=6 := by omega

private theorem line_of {a b c d e f g h : Nat}
    (k : projection3 ((a,c),(e,g)) ((b,d),(f,h))) : line a b c d e f g h := by
  obtain ⟨⟨⟨xa,xb⟩,xc,xd⟩,⟨⟨ya,yb⟩,yc,yd⟩,⟨⟨za,zb⟩,zc,zd⟩,hx,hy,hz,hh⟩ := k
  obtain ⟨xp,xw,xs,xe,xl⟩ := row2 hx
  obtain ⟨yp,yw,ys,ye,yl⟩ := row2 hy
  obtain ⟨zp,zw,zs,ze,zl⟩ := row2 hz
  clear hx hy hz
  change bound a b xa ya za ∧ bound c d xb yb zb ∧
    bound e f xc yc zc ∧ bound g h xd yd zd at hh
  obtain ⟨ha,hb,hc,hd⟩ := hh
  have ht : xa+xb+xc+xd + (ya+yb+yc+yd) + (za+zb+zc+zd) =
      a+2*b + (c+2*d) + (e+2*f) + (g+2*h) := by
    rw [← ha.1, ← hb.1, ← hc.1, ← hd.1]
    ac_rfl
  clear hd
  unfold line
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht]
    exact Nat.add_le_add (Nat.add_le_add xw yw) zw
  · rintro rfl rfl
    clear ht xw yw zw xs ys zs xe ye ze xl yl zl hb hc
    unfold bound at ha
    omega
  · rw [← ht]
    intro hsum
    clear ht xp yp zp xe ye ze xl yl zl
    obtain ⟨sx,sy,sz⟩ := slice_equal xw yw zw hsum
    exact ⟨triples (xs sx).1 (ys sy).1 (zs sz).1 hb.1,
           triples (xs sx).2 (ys sy).2 (zs sz).2 hc.1⟩
  · rintro rfl rfl rfl rfl
    obtain ⟨ex,ey,ez⟩ := small_even ha xp yp zp
    specialize xe ex
    specialize ye ey
    specialize ze ez
    clear ht xw yw zw xs ys zs xp yp zp xl yl zl ha
    unfold bound at hb hc
    omega
  · rintro rfl rfl rfl rfl
    intro he
    clear ht xw yw zw xs ys zs xp yp zp xe ye ze
    unfold bound at ha hb hc
    have vx := xl (by omega) (by omega)
    have vy := yl (by omega) (by omega)
    have vz := zl (by omega) (by omega)
    omega

private theorem sizes11 {a b c d : Nat} (vol : a+2*b+4*c+8*d=54)
    (wd : a+b+c+d=11) (s : 54 ≤ 9*a+10*b+6*c) (q : 6 ≤ 3*a+2*b) :
    (a=0 ∧ b=3 ∧ c=4 ∧ d=4) ∨ (a=0 ∧ b=5 ∧ c=1 ∧ d=5) := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> omega

private theorem sizes12 {a b c d : Nat} (vol : a+2*b+4*c+8*d=54)
    (wd : a+b+c+d=12) (s : 54 ≤ 9*a+10*b+6*c) (q : 6 ≤ 3*a+2*b) (hb : 4 ≤ b) :
    (a=0 ∧ b=5 ∧ c=3 ∧ d=4) ∨ (a=0 ∧ b=7 ∧ c=0 ∧ d=5) ∨
    (a=2 ∧ b=4 ∧ c=1 ∧ d=5) := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> omega

private theorem forced11 {a b c d e f g h : Nat}
    (vol : a+2*(b+c+e)+4*(d+f+g)+8*h=54)
    (s : 54 ≤ 9*a + 10*(b+c+e) + 6*(d+f+g))
    (q : 6 ≤ 3*a + 2*(b+c+e))
    (l : line a b c d e f g h)
    (u : line a c b d e g f h)
    (v : line a e b f c g d h)
    (hw : a+(b+c+e)+(d+f+g)+h = 11) :
    a=0 ∧ b+c+e=3 ∧ d+f+g=4 ∧ h=4 := by
  rcases sizes11 vol hw s q with he|⟨ha,hb,hc,hh⟩
  · exact he
  clear vol s q hw
  have bl := l.2.1 ha
  have cl := u.2.1 ha
  have el := v.2.1 ha
  have ld := l.1
  have ud := u.1
  have vd := v.1
  clear l u v
  have : 2 ≤ b := by omega
  have : 2 ≤ c := by omega
  have : 2 ≤ e := by omega
  omega

private theorem choose11 {b c d e f g : Nat}
    (hb : b+c+e=3) (hc : d+f+g=4)
    (l : line 0 b c d e f g 4)
    (u : line 0 c b d e g f 4)
    (v : line 0 e b f c g d 4) (he : b=3) :
    c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=4 := by
  have dz := l.2.2.2.1 rfl he (by omega) (by omega)
  have ul := u.1
  have vl := v.1
  have ue := u.2.2.1
  clear l u v
  have hd : d ≤ 1 := by omega
  have hf : f ≤ 1 := by omega
  by_cases hy : f=1
  · have hh := (ue (by omega)).1
    omega
  · omega

private theorem forced12 {a b c d e f g h : Nat}
    (vol : a+2*(b+c+e)+4*(d+f+g)+8*h=54)
    (s : 54 ≤ 9*a + 10*(b+c+e) + 6*(d+f+g))
    (q : 6 ≤ 3*a + 2*(b+c+e))
    (l : line a b c d e f g h)
    (u : line a c b d e g f h)
    (v : line a e b f c g d h)
    (hw : a+(b+c+e)+(d+f+g)+h = 12) : b ≤ 3 := by
  apply Nat.le_of_not_lt
  intro hbt
  have branch := sizes12 vol hw s q (by omega : 4 ≤ b+c+e)
  clear vol s q hw
  have ul := u.1
  have vl := v.1
  have ue := u.2.2.1
  have ve := v.2.2.1
  have uz := u.2.1
  have vz := v.2.1
  have z := l.2.2.2.2
  clear l u v
  rcases branch with ⟨rfl,hb,hc,rfl⟩|⟨rfl,hb,hc,rfl⟩|⟨rfl,hb,hc,rfl⟩
  · specialize uz rfl
    specialize vz rfl
    specialize z rfl (by omega) (by omega) (by omega)
    have hd : d ≤ 1 := by omega
    have hf : f ≤ 1 := by omega
    by_cases hy : f=1
    · have hh := (ue (by omega)).1
      omega
    · have hh := (ve (by omega)).1
      omega
  · specialize uz rfl
    specialize vz rfl
    omega
  · have hh := (ue (by omega)).1
    omega

private theorem swap {a b c d e f g h : Nat}
    (hh : line a b c d e f g h) : line a b e f c d g h := by
  obtain ⟨u,v,w,y,z⟩ := hh
  unfold line
  refine ⟨by omega,v,fun t => ?_,?_,?_⟩
  · exact And.symm (w (by omega))
  · intro ha hb he hc
    rw [Nat.add_comm]; exact y ha hb hc he
  · intro ha hb he hc
    rw [Nat.add_comm]; exact z ha hb hc he

/-- The only possible pair supports at size eleven, and three bounds
on the one-axis counts at size twelve. -/
theorem rigid (x : P3) (h : ok3 x) : rigidP x := by
  rcases x with ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,g,j⟩
  simp only [ok3, c30, c31, c32, c33, l300, l301, l310, l311, l320, l321] at h
  obtain ⟨vol,_,s,q,h1,h2,h3⟩ := h
  have l := line_of h1
  have u := line_of h2
  have v := line_of h3
  clear h1 h2 h3
  simp only [rigidP, size3, c30, c31, c32, c33]
  constructor
  · intro hw
    obtain ⟨rfl,hb,hc,rfl⟩ := forced11 vol s q l u v hw
    clear vol s q hw
    have h₁ := l.2.1 rfl
    have h₂ := u.2.1 rfl
    have h₃ := v.2.1 rfl
    have exists3 (p q r : Nat) (hs : p+q+r=3) (hp : p≠1) (hq : q≠1) (hr : r≠1) :
        p=3 ∨ q=3 ∨ r=3 := by omega
    have choice := exists3 b c e hb h₁ h₂ h₃
    rcases choice with he|he|he
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := choose11 hb hc l u v he
      exact Or.inl (by rw [he])
    · have vv : line 0 e c g b f d 4 := swap v
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := choose11 (by omega) (by omega) u l vv he
      exact Or.inr (Or.inl (by rw [he]))
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := choose11 (by omega) (by omega) v (swap l) (swap u) he
      exact Or.inr (Or.inr (by rw [he]))
  · intro hw
    refine ⟨forced12 vol s q l u v hw, ?_, ?_⟩
    · rw [Nat.add_comm b c] at vol s q hw
      rw [Nat.add_right_comm d f g] at vol s hw
      exact forced12 vol s q u l (swap v) hw
    · have e₁ : b+c+e=e+b+c := by ac_rfl
      have e₂ : d+f+g=f+g+d := by ac_rfl
      rw [e₁] at vol s q hw
      rw [e₂] at vol s hw
      exact forced12 vol s q v (swap l) (swap u) hw

end Ternary.Support
