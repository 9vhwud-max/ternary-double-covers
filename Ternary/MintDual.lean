import Init

/-! Two simultaneous tariffs for an even list on pure tricolour axes.
All entries are integers in sixteenths. -/
namespace Ternary.MintDual
set_option maxHeartbeats 4200000

def basic : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 16
  | 3 => 32
  | 4 => 48
  | 5 => 64
  | 6 => 84
  | 7 => 100
  | 8 => 122
  | 9 => 144
  | 10 => 161
  | 11 => 185
  | 12 => 207
  | 13 => 230
  | _ => 254

def joint : Nat → Nat
  | 0 => 0
  | 1 => 16
  | 2 => 32
  | 3 => 48
  | 4 => 72
  | 5 => 96
  | 6 => 120
  | 7 => 148
  | 8 => 172
  | 9 => 202
  | 10 => 232
  | 11 => 257
  | 12 => 289
  | 13 => 320
  | _ => 350

def plain (x y z : Nat) := basic x + basic y + basic z

def fee (n x y z : Nat) :=
  let p := plain x y z
  let a := min (n-x) (min (n-y) (n-z))
  let r := min (p + 16*a) (min (joint x+basic y+basic z)
    (min (basic x+joint y+basic z) (basic x+basic y+joint z)))
  if x=8 ∧ y=8 ∧ z=8 then min r 414 else r

private def ok (n x y : Nat) : Bool :=
  let z := 2*n-(x+y)
  if 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ z < n then
    let p := plain x y z
    let r := fee n x y z
    decide (r ≤ 2*basic n ∧ p+16*n ≤ 2*joint n ∧ (n=8 → p+r ≤ 456))
  else true

private theorem cert : ∀ n : Fin 15, ∀ x y : Fin n.val, ok n.val x.val y.val = true :=
  by decide +kernel

theorem numeric (n x y z : Nat) (small : n ≤ 14) (sum : x+y+z=2*n)
    (a : 2 ≤ x ∧ x < n) (b : 2 ≤ y ∧ y < n) (c : 2 ≤ z ∧ z < n) :
    fee n x y z ≤ 2*basic n ∧ plain x y z+16*n ≤ 2*joint n ∧
      (n=8 → plain x y z + fee n x y z ≤ 456) := by
  have h : ok n x y = true := cert ⟨n,by omega⟩ ⟨x,a.2⟩ ⟨y,b.2⟩
  simp only [ok,show 2*n-(x+y)=z by omega,ite_eq_left
    (show 2≤x ∧ 2≤y ∧ 2≤z ∧ z<n by omega),decide_eq_true_eq] at h
  exact h

def Bound (n T B W : Nat) : Prop :=
  16*B ≤ T*basic n ∧ 16*(B+W) ≤ T*joint n ∧ (n=8 → 16*(2*B+W) ≤ T*292)

theorem terminal (n T B W : Nat) (small : n ≤ 14) (ordinary : 2*B ≤ T*n)
    (prior : 2*W ≤ T*n) : Bound n T B W := by
  have a : 8*n ≤ basic n ∧ 16*n ≤ joint n :=
    (show ∀ i : Fin 15, 8*i.val ≤ basic i.val ∧ 16*i.val ≤ joint i.val by decide) ⟨n,by omega⟩
  have p := Nat.mul_le_mul_left T a.1
  have q := Nat.mul_le_mul_left T a.2
  rw [Nat.mul_left_comm T 8] at p
  rw [Nat.mul_left_comm T 16] at q
  refine ⟨by omega,by omega,?_⟩
  intro e;subst n;omega

private theorem payMin {A T b c : Nat} (p : A ≤ T*b) (q : A ≤ T*c) : A ≤ T*min b c := by
  rcases Nat.le_total b c with l|l
  · rw [Nat.min_eq_left l];exact p
  · rw [Nat.min_eq_right l];exact q

private theorem weighted (n x y z T F X Y Z : Nat)
    (a : Bound x T X F) (b : Bound y T Y F) (c : Bound z T Z F)
    (u : F ≤ T*(n-x)) (v : F ≤ T*(n-y)) (w : F ≤ T*(n-z)) :
    16*(X+Y+Z) ≤ T*plain x y z ∧ 16*(F+(X+Y+Z)) ≤ T*fee n x y z := by
  have p : 16*(X+Y+Z) ≤ T*plain x y z := by
    simp only [plain,Nat.mul_add]
    have := a.1;have := b.1;have := c.1;omega
  have d := payMin u (payMin v w)
  have r : 16*(F+(X+Y+Z)) ≤ T*min (plain x y z + 16*min (n-x) (min (n-y) (n-z)))
      (min (joint x+basic y+basic z) (min (basic x+joint y+basic z) (basic x+basic y+joint z))) := by
    have := a.1;have := b.1;have := c.1
    have := a.2.1;have := b.2.1;have := c.2.1
    refine payMin ?_ (payMin ?_ (payMin ?_ ?_))
    · rw [Nat.mul_add T,Nat.mul_left_comm T 16];omega
    all_goals simp only [Nat.mul_add];omega
  refine ⟨p,?_⟩
  unfold fee
  dsimp only
  split
  · next h =>
    refine payMin r ?_
    have a8 := a.2.2 h.1
    have b8 := b.2.2 h.2.1
    have c8 := c.1
    rw [h.2.2,show basic 8=122 by rfl] at c8
    omega
  exact r

theorem combine (n x y z T B W F X Y Z : Nat)
    (small : n ≤ 14) (sum : x+y+z=2*n)
    (hx : 2 ≤ x ∧ x < n) (hy : 2 ≤ y ∧ y < n) (hz : 2 ≤ z ∧ z < n)
    (a : Bound x T X F) (b : Bound y T Y F) (c : Bound z T Z F)
    (u : F ≤ T*(n-x)) (v : F ≤ T*(n-y)) (w : F ≤ T*(n-z))
    (bill : B = F + (X+Y+Z)) (budget : 2*W + 2*F ≤ T*2*n) :
    Bound n (T*2) B W := by
  obtain ⟨p,r⟩ := weighted n x y z T F X Y Z a b c u v w
  obtain ⟨m,l,k⟩ := numeric n x y z small sum hx hy hz
  have g := Nat.mul_le_mul_left T m
  have h := Nat.mul_le_mul_left T l
  rw [←Nat.mul_assoc T 2] at g
  rw [Nat.mul_add,Nat.mul_left_comm T 16,←Nat.mul_assoc T 2] at h
  rw [Nat.mul_assoc T 2,Nat.mul_left_comm T 2] at budget
  refine ⟨by omega,by omega,fun e => ?_⟩
  have q := Nat.mul_le_mul_left T (k e)
  rw [Nat.mul_add] at q
  subst n;omega

end Ternary.MintDual
