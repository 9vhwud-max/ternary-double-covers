import Ternary.MallowFour

/-! Forward composition of the six edge counts followed by a bounded composition of the four missing-axis counts. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def place (a i j k l p q r s t u n z : Nat) : Bool :=
  if normal i j k l p q r s t u &&
     edge a i j p k q l r &&
     edge a j i p k s l t &&
     edge a k i q j s l u &&
     edge a l i r j t k u then
    let b0 := i+p+q+r+n+z
    let b1 := j+p+s+t+n+z
    let b2 := k+q+s+u+n+z
    let b3 := l+r+t+u+n+z
    if b0 < 13 ∨ b1 < 13 ∨ b2 < 13 ∨ b3 < 13 then true else
    over n (b0-13) (b1-13) (b2-13) (b3-13) fun v w x y =>
      !(passes (form a i j k l p q r s t u v w x y z))
  else true

def branches (a i j k l c n z : Nat) : Bool :=
  upto (fun p =>
  upto (fun q =>
  upto (fun r =>
  upto (fun s =>
  upto (fun t => place a i j k l p q r s t (c-p-q-r-s-t) n z)
    (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

def sweep4 (a b c n z : Nat) : Bool :=
  upto (fun i =>
    interval i ((b-i)/3) fun j =>
    interval j ((b-i-j)/2) fun k =>
      let l := b-i-j-k
      if singles a i j k l then branches a i j k l c n z else true) (b/4)

theorem place_use {a i j k l p q r s t u v w x y z : Nat}
    (hh : place a i j k l p q r s t u (v+w+x+y) z = true)
    (ord : normal i j k l p q r s t u = true)
    (sc : cheap (form a i j k l p q r s t u v w x y z) = true)
    (pa : widths (form a i j k l p q r s t u v w x y z))
    (real : passes (form a i j k l p q r s t u v w x y z) = true) : False := by
  change (edge a i j p k q l r && edge a j i p k s l t && edge a k i q j s l u && edge a l i r j t k u) = true at sc
  simp only [Bool.and_eq_true] at sc
  have g0 := sc.1.1.1
  have g1 := sc.1.1.2
  have g2 := sc.1.2
  have g3 := sc.2
  simp only [place,ord,g0,g1,g2,g3,Bool.true_and,ite_true] at hh
  obtain ⟨j0,j1,j2,j3⟩ := pa
  have f0 : 13 + v ≤ i+p+q+r+(v+w+x+y)+z := by
    change 13 ≤ wt (l401 (form a i j k l p q r s t u v w x y z)) at j0
    simp only [l401,wt,c30,c31,c32,c33,form] at j0
    omega
  have f1 : 13 + w ≤ j+p+s+t+(v+w+x+y)+z := by
    change 13 ≤ wt (l411 (form a i j k l p q r s t u v w x y z)) at j1
    simp only [l411,wt,c30,c31,c32,c33,form] at j1
    omega
  have f2 : 13 + x ≤ k+q+s+u+(v+w+x+y)+z := by
    change 13 ≤ wt (l421 (form a i j k l p q r s t u v w x y z)) at j2
    simp only [l421,wt,c30,c31,c32,c33,form] at j2
    omega
  have f3 : 13 + y ≤ l+r+t+u+(v+w+x+y)+z := by
    change 13 ≤ wt (l431 (form a i j k l p q r s t u v w x y z)) at j3
    simp only [l431,wt,c30,c31,c32,c33,form] at j3
    omega
  rw [ite_eq_right (by omega)] at hh
  have fin := over_use (v:=v) (w:=w) (x:=x) (y:=y) hh rfl (by omega) (by omega)
    (by omega) (by omega)
  simp [real] at fin

theorem sweep4_use {X : P4}
    (h : sweep4 (c40 X) (c41 X) (c42 X) (c43 X) (c44 X) = true)
    (ord : ordered X = true) (sc : cheap X = true) (pa : widths X) (un : Xylem.units X = true)
    (real : passes X = true) : False := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists X
  change sweep4 a (i+j+k+l) (p+q+s+r+t+u) (y+x+w+v) z = true at h
  change normal i j k l p q r s t u = true at ord
  have cmp := ord
  simp only [normal,decide_eq_true_eq] at cmp
  unfold sweep4 at h
  have hi := upto_use h (show i ≤ (i+j+k+l)/4 by omega)
  have hj := interval_use (i:=j) hi (by omega) (by omega)
  have hk := interval_use (i:=k) hj (by omega) (by omega)
  change singles a i j k l = true at un
  simp only [show i+j+k+l-i-j-k=l by omega,un,ite_true,branches] at hk
  have hp := upto_use (v:=p) hk (by omega)
  have hq := upto_use (v:=q) hp (by omega)
  have hr := upto_use (v:=r) hq (by omega)
  have hs := upto_use (v:=s) hr (by omega)
  have ht := upto_use (v:=t) hs (by omega)
  rw [show p+q+s+r+t+u-p-q-r-s-t = u by omega,
    show y+x+w+v=v+w+x+y by omega] at ht
  exact place_use ht ord sc pa real


end Ternary.Mallow
