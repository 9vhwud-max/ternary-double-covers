import Ternary.OakCards

/-! Simultaneous lower edge requirements and upper capacities in the three siblings. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- Existential column split, including the individual capacity of every sibling. -/
def split3 (n h : Nat) (f : Nat → Nat → Nat → Bool) :=
  !(upto (fun i => upto (fun j =>
    if i+j ≤ n ∧ n ≤ i+j+h then !(f i j (n-i-j)) else true) h) h)

theorem split_ok {i j k h n : Nat} {f : Nat → Nat → Nat → Bool}
    (sum : n=i+j+k) (x : i ≤ h) (y : j ≤ h) (z : k ≤ h)
    (w : f i j k = true) : split3 n h f = true := by
  unfold split3
  have neg (b : Bool) (v : b=true → False) : (!b)=true := by cases b <;> simp_all
  apply neg
  intro ok
  have op := upto_use (v:=i) (n:=h) ok x
  have t := upto_use (v:=j) (n:=h) op y
  rw [ite_eq_left (by omega),show n-i-j=k by omega,w] at t
  contradiction

def triSum (x y z : Triple) : Triple :=
  (x.1+y.1+z.1,x.2.1+y.2.1+z.2.1,x.2.2+y.2.2+z.2.2)

def under (x : P3) (e : Triple) :=
  decide (e.1 ≤ x.1.2.2 ∧ e.2.1 ≤ x.2.1.2 ∧ e.2.2 ≤ x.2.2.1)

def combine (u v : P3) (a b c : List Triple) :=
  a.any fun x => under v x &&
    b.any fun y => under v y &&
    c.any fun z => under v z && under u (triSum x y z)

variable {u v x y z : P3}

private theorem cap (p : fits x v = true) {e : Triple} (h : smaller x e) :
    under v e = true := by
  simp only [Xylem.fits,Bool.and_eq_true,decide_eq_true_eq,P0] at p
  simp only [smaller,covers,P0] at h
  simp only [under,decide_eq_true_eq,P0]; omega

theorem combine_ok (s : Section u v x y z) (p : Local x) (q : Local y) (r : Local z) :
    combine u v (supply x) (supply y) (supply z) = true := by
  obtain ⟨a,ha,pa⟩ := p.supply_ok
  obtain ⟨b,hb,pb⟩ := q.supply_ok
  obtain ⟨c,hc,pc⟩ := r.supply_ok
  simp only [combine,List.any_eq_true,Bool.and_eq_true]
  refine ⟨a,ha,cap s.px pa,b,hb,cap s.py pb,c,hc,cap s.pz pc,?_⟩
  unfold under
  apply decide_eq_true
  rw [s.total]
  simp only [smaller,covers,triSum,add,shape,P0] at pa pb pc ⊢
  omega

def common (u v : P3) :=
  if c30 u ≤ 2 ∧ c31 u ≤ 13 then
    split3 (c30 u) (c30 v) fun a b c =>
    if a%2=0 ∧ b%2=0 ∧ c%2=0 then
      split3 u.1.1.2 v.1.1.2 fun i j k =>
      split3 u.1.2.1 v.1.2.1 fun l m n =>
      split3 u.2.1.1 v.2.1.1 fun p q r =>
      combine u v (cards a i l p) (cards b j m q) (cards c k n r)
    else false
  else true

theorem common_ok (s : Section u v x y z) (p : Local x) (q : Local y) (r : Local z) :
    common u v = true := by
  have ca := s.px; have cb := s.py; have cc := s.pz
  simp only [Xylem.fits,Bool.and_eq_true,decide_eq_true_eq] at ca cb cc
  unfold common
  split
  · refine split_ok (i:=c30 x) (j:=c30 y) (k:=c30 z) (by rw [s.total] <;> rfl)
      ca.1.1.1.1.1.1.2 cb.1.1.1.1.1.1.2 cc.1.1.1.1.1.1.2 ?_
    rw [ite_eq_left ⟨p.even,q.even,r.even⟩]
    refine split_ok (i:=x.1.1.2) (j:=y.1.1.2) (k:=z.1.1.2) (by rw [s.total] <;> rfl)
      ca.1.1.1.1.1.2 cb.1.1.1.1.1.2 cc.1.1.1.1.1.2 ?_
    refine split_ok (i:=x.1.2.1) (j:=y.1.2.1) (k:=z.1.2.1) (by rw [s.total] <;> rfl)
      ca.1.1.1.1.2 cb.1.1.1.1.2 cc.1.1.1.1.2 ?_
    refine split_ok (i:=x.2.1.1) (j:=y.2.1.1) (k:=z.2.1.1) (by rw [s.total] <;> rfl)
      ca.1.1.1.2 cb.1.1.1.2 cc.1.1.1.2 ?_
    exact combine_ok s p q r
  · rfl

end Ternary.Oak
