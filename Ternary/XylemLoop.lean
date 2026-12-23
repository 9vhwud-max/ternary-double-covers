import Ternary.XylemSort

/-! A forward sieve. Enumerate compositions of the rank totals subject
to the three adjacent comparisons. Each lower bound on an axis degree
gives an upper bound on the triple omitting that axis. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- A short list in the chosen order. Some orbits have more than one entry. -/
def shortlist : List P4 := [
  form 0 0 0 0 3 0 0 3 4 0 0 0 2 2 4 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 2 3 3 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 3 2 3 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 0 3 4 0 0 4 0 0 4 4,
  form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 2 5 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 3 4 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 3 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 3 0 4 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 3 0 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 4 0 4 0 4,
  form 0 0 0 0 3 0 0 3 0 3 3 0 0 0 5 5,
  form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5,
  form 0 0 0 0 3 0 0 3 0 3 3 0 1 0 4 5,
  form 0 0 0 0 3 0 0 3 0 3 3 1 0 0 4 5,
  form 0 0 0 0 3 0 3 0 3 0 3 0 0 5 0 5,
  form 0 0 0 0 3 0 3 0 4 0 2 0 0 5 0 5,
  form 0 0 0 0 3 0 3 0 4 2 0 2 0 3 0 5,
  form 0 0 0 0 3 0 3 2 4 0 0 0 2 3 0 5,
  form 0 0 0 2 3 4 0 0 0 0 0 4 5 0 0 4,
  form 0 0 0 2 3 4 0 0 0 0 0 5 4 0 0 4,
  form 0 0 0 2 3 4 0 0 0 0 2 3 3 0 0 5,
  form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5,
  form 0 0 0 0 7 0 0 1 0 1 1 0 1 0 6 5,
  form 0 0 0 0 7 0 0 1 0 1 1 1 0 0 6 5,
  form 0 0 0 0 9 0 0 0 0 0 0 0 0 0 8 5,
  form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5,
  form 0 0 0 0 9 0 0 0 0 0 0 0 2 0 6 5,
  form 0 0 0 0 9 0 0 0 0 0 0 2 0 0 6 5,
  form 0 0 0 0 9 0 0 0 2 0 0 0 0 0 5 6,
  form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4,
  form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4,
  form 2 0 0 0 0 0 0 4 4 0 0 2 2 2 2 4,
  form 2 0 0 0 0 0 0 4 4 0 0 4 0 0 4 4,
  form 2 0 0 0 0 0 0 5 3 0 0 4 0 0 4 4,
  form 2 0 0 0 0 0 0 3 0 3 4 0 0 0 5 5,
  form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5,
  form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5,
  form 2 0 0 0 0 0 0 3 0 3 4 1 0 0 4 5,
  form 2 0 0 0 2 0 0 2 0 2 3 0 0 2 4 5,
  form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6,
  form 2 0 0 0 8 0 0 0 0 0 0 0 0 0 6 6]

def interval (lo hi : Nat) (f : Nat → Bool) :=
  if hi < lo then true else upto (fun i => f (lo+i)) (hi-lo)

theorem interval_use {lo hi i} {f : Nat → Bool} (h : interval lo hi f = true)
    (l : lo ≤ i) (u : i ≤ hi) : f i = true := by
  unfold interval at h
  rw [ite_eq_right (by omega)] at h
  have g := upto_use h (show i-lo ≤ hi-lo by omega)
  simpa only [Nat.add_sub_of_le l] using g

def over (n a b c d : Nat) (f : Nat → Nat → Nat → Nat → Bool) :=
  if a+b+c+d < n then true else
  interval (n-(b+c+d)) (min n a) fun v =>
  interval (n-v-(c+d)) (min (n-v) b) fun w =>
  interval (n-v-w-d) (min (n-v-w) c) fun x =>
    f v w x (n-v-w-x)

theorem over_use {f : Nat → Nat → Nat → Nat → Bool} {v w x y n a b c d : Nat}
    (h : over n a b c d f = true)
    (sum : v+w+x+y = n) (av : v ≤ a) (bw : w ≤ b) (cx : x ≤ c) (dy : y ≤ d) :
    f v w x y = true := by
  unfold over at h
  rw [ite_eq_right (by omega)] at h
  have g := interval_use (i:=v) h (by omega) (by omega)
  have j := interval_use (i:=w) g (by omega) (by omega)
  have k := interval_use (i:=x) j (by omega) (by omega)
  simpa only [show n-v-w-x=y by omega] using k

/-- Try an axis of least degree first. -/
def select (B : P4) (d e f g : Nat) :=
  if d ≤ e ∧ d ≤ f ∧ d ≤ g then pass (l400 B) (l401 B)
  else if e ≤ f ∧ e ≤ g then pass (l410 B) (l411 B)
  else if f ≤ g then pass (l420 B) (l421 B)
  else pass (l430 B) (l431 B)

theorem select_ok {B : P4} (h : scan B = true) (d e f g) : select B d e f g = true := by
  simp only [scan,Bool.and_eq_true] at h
  simp [select,h.1.1.1,h.1.1.2,h.1.2,h.2]

def leaf (X : P4) (d e f g : Nat) :=
  !(select X d e f g && scan X) || shortlist.contains X

def assign (a i j k l p q r s t u n z : Nat) : Bool :=
  if normal i j k l p q r s t u &&
     admissible a i j p k q l r &&
     admissible a j i p k s l t &&
     admissible a k i q j s l u &&
     admissible a l i r j t k u then
    let b0 := i+p+q+r+n+z
    let b1 := j+p+s+t+n+z
    let b2 := k+q+s+u+n+z
    let b3 := l+r+t+u+n+z
    let m0 := short a i j p k q l r
    let m1 := short a j i p k s l t
    let m2 := short a k i q j s l u
    let m3 := short a l i r j t k u
    if b0 < m0 ∨ b1 < m1 ∨ b2 < m2 ∨ b3 < m3 then true else
    over n (b0-m0) (b1-m1) (b2-m2) (b3-m3) fun v w x y =>
      leaf (form a i j k l p q r s t u v w x y z) (b0-v) (b1-w) (b2-x) (b3-y)
  else true

def edges (a i j k l c n z : Nat) : Bool :=
  upto (fun p =>
  upto (fun q =>
  upto (fun r =>
  upto (fun s =>
  upto (fun t => assign a i j k l p q r s t (c-p-q-r-s-t) n z)
    (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

def survey (a b c n z : Nat) : Bool :=
  upto (fun i =>
    interval i ((b-i)/3) fun j =>
    interval j ((b-i-j)/2) fun k =>
      let l := b-i-j-k
      if singles a i j k l then edges a i j k l c n z else true) (b/4)

theorem assign_use {a i j k l p q r s t u v w x y z : Nat}
    (hh : assign a i j k l p q r s t u (v+w+x+y) z = true)
    (ord : normal i j k l p q r s t u = true)
    (sc : scored (form a i j k l p q r s t u v w x y z) = true)
    (pa : paid (form a i j k l p q r s t u v w x y z))
    (real : scan (form a i j k l p q r s t u v w x y z) = true) :
    form a i j k l p q r s t u v w x y z ∈ shortlist := by
  change (admissible a i j p k q l r && admissible a j i p k s l t && admissible a k i q j s l u && admissible a l i r j t k u) = true at sc
  simp only [Bool.and_eq_true] at sc
  have g0 := sc.1.1.1
  have g1 := sc.1.1.2
  have g2 := sc.1.2
  have g3 := sc.2
  simp only [assign,ord,g0,g1,g2,g3,Bool.true_and,ite_true] at hh
  obtain ⟨j0,j1,j2,j3⟩ := pa
  have f0 : short a i j p k q l r + v ≤ i+p+q+r+(v+w+x+y)+z := by
    change short a i j p k q l r ≤ wt (l401 (form a i j k l p q r s t u v w x y z)) at j0
    simp only [l401,wt,c30,c31,c32,c33,form] at j0
    omega
  have f1 : short a j i p k s l t + w ≤ j+p+s+t+(v+w+x+y)+z := by
    change short a j i p k s l t ≤ wt (l411 (form a i j k l p q r s t u v w x y z)) at j1
    simp only [l411,wt,c30,c31,c32,c33,form] at j1
    omega
  have f2 : short a k i q j s l u + x ≤ k+q+s+u+(v+w+x+y)+z := by
    change short a k i q j s l u ≤ wt (l421 (form a i j k l p q r s t u v w x y z)) at j2
    simp only [l421,wt,c30,c31,c32,c33,form] at j2
    omega
  have f3 : short a l i r j t k u + y ≤ l+r+t+u+(v+w+x+y)+z := by
    change short a l i r j t k u ≤ wt (l431 (form a i j k l p q r s t u v w x y z)) at j3
    simp only [l431,wt,c30,c31,c32,c33,form] at j3
    omega
  rw [ite_eq_right (by omega)] at hh
  have fin := over_use (v:=v) (w:=w) (x:=x) (y:=y) hh rfl (by omega) (by omega)
    (by omega) (by omega)
  simp only [leaf, select_ok real, real, Bool.and_true,Bool.not_true,Bool.false_or] at fin
  exact List.contains_iff_mem.mp fin

theorem survey_use {X : P4}
    (h : survey (c40 X) (c41 X) (c42 X) (c43 X) (c44 X) = true)
    (ord : ordered X = true) (sc : scored X = true) (pa : paid X) (un : units X = true)
    (real : scan X = true) : X ∈ shortlist := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists X
  change survey a (i+j+k+l) (p+q+s+r+t+u) (y+x+w+v) z = true at h
  change normal i j k l p q r s t u = true at ord
  have cmp := ord
  simp only [normal,decide_eq_true_eq] at cmp
  unfold survey at h
  have hi := upto_use h (show i ≤ (i+j+k+l)/4 by omega)
  have hj := interval_use (i:=j) hi (by omega) (by omega)
  have hk := interval_use (i:=k) hj (by omega) (by omega)
  change singles a i j k l = true at un
  simp only [show i+j+k+l-i-j-k=l by omega,un,ite_true,edges] at hk
  have hp := upto_use (v:=p) hk (by omega)
  have hq := upto_use (v:=q) hp (by omega)
  have hr := upto_use (v:=r) hq (by omega)
  have hs := upto_use (v:=s) hr (by omega)
  have ht := upto_use (v:=t) hs (by omega)
  rw [show p+q+s+r+t+u-p-q-r-s-t = u by omega,
    show y+x+w+v=v+w+x+y by omega] at ht
  exact assign_use ht ord sc pa real

end Ternary.Xylem
