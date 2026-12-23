import Ternary.OakJoin

/-! A search in four ranks. The entry of size four never occurs in any test. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def across4 (f : P3 → P3 → Bool) (x : P4) :=
  f (Xylem.mass (l400 x) (l401 x)) (add (l400 x) (l401 x)) &&
  f (Xylem.mass (l410 x) (l411 x)) (add (l410 x) (l411 x)) &&
  f (Xylem.mass (l420 x) (l421 x)) (add (l420 x) (l421 x)) &&
  f (Xylem.mass (l430 x) (l431 x)) (add (l430 x) (l431 x))

def meets (x : P4) := across4 down x && across4 common x

theorem meets_ok {L : List (Box 4)} (h : Modular L) : meets (table L) = true := by
  have ok (i : Fin 4) (v : Fin 3) := leaf (Active.Modular.restrict h i v)
  have price (i : Fin 4) := down_ok (bundle h i) (ok i 0) (ok i 1) (ok i 2)
  have data (i : Fin 4) := common_ok (bundle h i) (ok i 0) (ok i 1) (ok i 2)
  simp only [meets,across4,Bool.and_eq_true]
  exact ⟨⟨⟨⟨price 0,price 1⟩,price 2⟩,price 3⟩,⟨⟨⟨data 0,data 1⟩,data 2⟩,data 3⟩⟩

def testGrid (a i j k l p q r s t u n : Nat) : Bool :=
  if normal i j k l p q r s t u && grid4 a i j k l p q r s t u then
    over n n n n n fun v w x y =>
      !(meets (form a i j k l p q r s t u v w x y 0))
  else true

def expand (a i j k l c n : Nat) : Bool :=
  upto (fun p =>
  upto (fun q =>
  upto (fun r =>
  upto (fun s =>
  upto (fun t => testGrid a i j k l p q r s t (c-p-q-r-s-t) n)
    (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

def look (a b c n : Nat) : Bool :=
  upto (fun i =>
    interval i ((b-i)/3) fun j =>
    interval j ((b-i-j)/2) fun k =>
      let l := b-i-j-k
      if singles a i j k l then expand a i j k l c n else true) (b/4)

theorem look_use {X : P4}
    (h : look (c40 X) (c41 X) (c42 X) (c43 X) = true)
    (ord : ordered X = true) (sc : gate4 X = true) (un : Xylem.units X = true)
    (real : meets X = true) : False := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists X
  change look a (i+j+k+l) (p+q+s+r+t+u) (y+x+w+v) = true at h
  change normal i j k l p q r s t u = true at ord
  have cmp := ord
  simp only [normal,decide_eq_true_eq] at cmp
  unfold look at h
  have hi := upto_use h (show i ≤ (i+j+k+l)/4 by omega)
  have hj := interval_use (i:=j) hi (by omega) (by omega)
  have hk := interval_use (i:=k) hj (by omega) (by omega)
  change singles a i j k l = true at un
  simp only [show i+j+k+l-i-j-k=l by omega,un,ite_true,expand] at hk
  have hp := upto_use (v:=p) hk (by omega)
  have hq := upto_use (v:=q) hp (by omega)
  have hr := upto_use (v:=r) hq (by omega)
  have hs := upto_use (v:=s) hr (by omega)
  have ht := upto_use (v:=t) hs (by omega)
  rw [show p+q+s+r+t+u-p-q-r-s-t = u by omega,
    show y+x+w+v=v+w+x+y by omega] at ht
  change grid4 a i j k l p q r s t u = true at sc
  simp only [testGrid,ord,sc,Bool.true_and,ite_true] at ht
  have yes := over_use (v:=v) (w:=w) (x:=x) (y:=y) ht rfl (by omega) (by omega)
    (by omega) (by omega)
  have good : meets (form a i j k l p q r s t u v w x y 0) = true := real
  rw [good] at yes
  contradiction

end Ternary.Oak
