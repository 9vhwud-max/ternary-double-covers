import Ternary.NettleCut

/-! Compose in low-to-high rank order and retain the two possible survivors. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def remnant (X : P4) : Prop :=
  X = form 0 0 0 0 3 0 3 0 4 0 0 3 0 4 0 5 ∨
  X = form 0 0 0 0 3 0 3 0 4 0 0 0 3 4 0 5

set_option synthInstance.maxSize 2048 in
instance (X : P4) : Decidable (remnant X) := by unfold remnant; infer_instance

def narrowCut (A B : P3) :=
  decide (36 ≤ wt (Xylem.mass A B)) || checkSection A B

def quick (x : P4) :=
  narrowCut (l400 x) (l401 x) && narrowCut (l410 x) (l411 x) &&
  narrowCut (l420 x) (l421 x) && narrowCut (l430 x) (l431 x)

theorem quick_of {x : P4} (h : compatible x = true) : quick x = true := by
  simp only [compatible,Bool.and_eq_true] at h
  simp only [quick,narrowCut,h.1.1.1,h.1.1.2,h.1.2,h.2,Bool.or_true,Bool.and_true]

def pack (a i j k l p q r s t u n z : Nat) : Bool :=
  if normal i j k l p q r s t u &&
     grid4 a i j k l p q r s t u then
    let b0 := i+p+q+r+n+z
    let b1 := j+p+s+t+n+z
    let b2 := k+q+s+u+n+z
    let b3 := l+r+t+u+n+z
    if b0 < 12 ∨ b1 < 12 ∨ b2 < 12 ∨ b3 < 12 then true else
    over n (b0-12) (b1-12) (b2-12) (b3-12) fun v w x y =>
      let X := form a i j k l p q r s t u v w x y z
      !(passes X && quick X && compatible X) || decide (remnant X)
  else true

def expand22 (a i j k l c n z : Nat) : Bool :=
  upto (fun p =>
  upto (fun q =>
  upto (fun r =>
  upto (fun s =>
  upto (fun t => pack a i j k l p q r s t (c-p-q-r-s-t) n z)
    (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

def scan (a b c n z : Nat) : Bool :=
  upto (fun i =>
    interval i ((b-i)/3) fun j =>
    interval j ((b-i-j)/2) fun k =>
      let l := b-i-j-k
      if singles a i j k l then expand22 a i j k l c n z else true) (b/4)

theorem pack_use {a i j k l p q r s t u v w x y z : Nat}
    (hh : pack a i j k l p q r s t u (v+w+x+y) z = true)
    (ord : normal i j k l p q r s t u = true)
    (sc : gate4 (form a i j k l p q r s t u v w x y z) = true)
    (pa : wide (form a i j k l p q r s t u v w x y z))
    (pre : passes (form a i j k l p q r s t u v w x y z) = true) (real : compatible (form a i j k l p q r s t u v w x y z) = true) :
    remnant (form a i j k l p q r s t u v w x y z) := by
  change grid4 a i j k l p q r s t u = true at sc
  simp only [pack,ord,sc,Bool.true_and,ite_true] at hh
  obtain ⟨j0,j1,j2,j3⟩ := pa
  have f0 : 12 + v ≤ i+p+q+r+(v+w+x+y)+z := by
    change 12 ≤ wt (l401 (form a i j k l p q r s t u v w x y z)) at j0
    simp only [l401,wt,c30,c31,c32,c33,form] at j0
    omega
  have f1 : 12 + w ≤ j+p+s+t+(v+w+x+y)+z := by
    change 12 ≤ wt (l411 (form a i j k l p q r s t u v w x y z)) at j1
    simp only [l411,wt,c30,c31,c32,c33,form] at j1
    omega
  have f2 : 12 + x ≤ k+q+s+u+(v+w+x+y)+z := by
    change 12 ≤ wt (l421 (form a i j k l p q r s t u v w x y z)) at j2
    simp only [l421,wt,c30,c31,c32,c33,form] at j2
    omega
  have f3 : 12 + y ≤ l+r+t+u+(v+w+x+y)+z := by
    change 12 ≤ wt (l431 (form a i j k l p q r s t u v w x y z)) at j3
    simp only [l431,wt,c30,c31,c32,c33,form] at j3
    omega
  rw [ite_eq_right (by omega)] at hh
  have fin := over_use (v:=v) (w:=w) (x:=x) (y:=y) hh rfl (by omega) (by omega)
    (by omega) (by omega)
  simpa only [quick_of real,pre,real,Bool.and_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using fin

theorem scan_use {X : P4}
    (h : scan (c40 X) (c41 X) (c42 X) (c43 X) (c44 X) = true)
    (ord : ordered X = true) (sc : gate4 X = true) (pa : wide X) (un : Xylem.units X = true)
    (pre : passes X = true) (real : compatible X = true) : remnant X := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists X
  change scan a (i+j+k+l) (p+q+s+r+t+u) (y+x+w+v) z = true at h
  change normal i j k l p q r s t u = true at ord
  have cmp := ord
  simp only [normal,decide_eq_true_eq] at cmp
  unfold scan at h
  have hi := upto_use h (show i ≤ (i+j+k+l)/4 by omega)
  have hj := interval_use (i:=j) hi (by omega) (by omega)
  have hk := interval_use (i:=k) hj (by omega) (by omega)
  change singles a i j k l = true at un
  simp only [show i+j+k+l-i-j-k=l by omega,un,ite_true,expand22] at hk
  have hp := upto_use (v:=p) hk (by omega)
  have hq := upto_use (v:=q) hp (by omega)
  have hr := upto_use (v:=r) hq (by omega)
  have hs := upto_use (v:=s) hr (by omega)
  have ht := upto_use (v:=t) hs (by omega)
  rw [show p+q+s+r+t+u-p-q-r-s-t = u by omega,
    show y+x+w+v=v+w+x+y by omega] at ht
  exact pack_use ht ord sc pa pre real


end Ternary.Nettle
