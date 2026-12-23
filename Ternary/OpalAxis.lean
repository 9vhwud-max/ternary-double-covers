import Ternary.OpalResidue
import Ternary.OpalScale
import Ternary.OpalBase

/-! An unrestricted star-axis budget with parity refunds and mask collisions. -/
namespace Ternary.Opal
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore CometCore NovaSlope OpalScale
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 3800000
variable {d : Nat} {A M : List (Box (d+1))}

theorem geometric (k D : Nat) : OpalScale.Bound (2^k) (17*3^k) (88+12*k) D := by
  refine restart 17 88 (by decide) ?_ k D
  intro n B p s
  rw [Nat.one_mul] at s
  have t := OpalBase.start p s
  rw [Nat.mul_left_comm (2^n) 3] at t
  rw [Nat.one_mul,Nat.one_mul]
  exact t

theorem deficit {D} {L U : List (Box D)} (h : Mixed L U) (k g : Nat)
    (size : 2^k*L.length ≤ 17*3^k) (gap : L.length+U.length+g ≤ 2^D) :
    72*(2^k*(L.length+g)) + 3*save (17*3^k) (2^k*L.length) ≤
      (88+12*k)*(2^k*L.length) := by
  have t := geometric k D (L:=L) (fun x => by have := h x;omega) size
  have u := Nat.mul_le_mul_left (2^k) (Nat.le_trans (Lime.demand h gap) (NovaCover.dominates L))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos D)
  unfold Bill at t
  rw [Nat.mul_comm (L.length+g),Nat.mul_left_comm (2^k) (2^D)] at u
  rw [Nat.mul_add,Nat.mul_left_comm (2^D) 72,Nat.mul_left_comm (2^D) 3]
  omega

theorem star (h : Mixed A M) (i : Fin (d+1)) :
    2*Kite.risk (singles M i)+3*(2^d*2^d) ≤
      3*(MintChain.freeBill A i + 2^d*total M (flag i)) := by
  have p (x : Window d) :
      2*(Kite.shared (singles M i) x * count (singles M i) x)+3 ≤
        3*(bit A (KiteFace.star i x)+count (singles M i) x) := by
    have a := Kite.account h (KiteFace.star i x)
    unfold Kite.shared at a ⊢
    rw [NovaCover.freeCount] at a
    exact a
  have t := census_mono 1 1 p
  rw [census_add,census_mul,census_const,census_mul,census_add,census_count,
    show 1+3*1=2*2 by rfl,Nat.mul_pow,←Kite.book,LimeProfile.singles] at t
  exact t

def pairLoss (A : List (Box (d+1))) (i : Fin (d+1)) :=
  2^d*A.length - (2^d*total A (flag i)+classes A i Side.omitOne)

theorem exactLoss (A : List (Box (d+1))) (i : Fin (d+1)) :
    pairLoss A i + (2^d*total A (flag i)+classes A i Side.omitOne) = 2^d*A.length := by
  have e := Nat.mul_le_mul_left (2^d) (Nat.le_of_eq (LimeCore.split A i))
  have t (v) := cap (bucket A i (.omitOne v))
  have := t 0;have := t 1;have := t 2
  unfold pairLoss
  simp only [classes,sum3,Nat.mul_add] at e ⊢
  omega

def extra (A M : List (Box (d+1))) (i : Fin (d+1)) :=
  4*Kite.risk (singles M i)+2*pairLoss A i+classes A i Side.one

theorem refined (h : Mixed A M) (i : Fin (d+1)) :
    extra A M i + 2*(2^d*(3*2^d+total A (flag i))) ≤
      6*NovaCover.weight (singles A i)+2*(2^d*(3*total M (flag i)+A.length)) := by
  have e := exactLoss A i
  have := star h i
  have := (residues (A:=A) (fun t => by have := h t;omega) i).2
  unfold extra
  simp only [Nat.mul_add,Nat.mul_left_comm (2^d) 3]
  omega

private theorem payAxis (T a t r x y W L : Nat)
    (p : L+2*(T*x) ≤ 6*W+2*(T*y)) (q : Nat) (v : Bill T t r q (a*W)) :
    12*(a*L) + T*(24*(a*x)+3*save t q) ≤ T*(r*q+24*(a*y)) := by
  have u := Nat.mul_le_mul_left a p
  simp only [Nat.mul_add,Nat.mul_left_comm a 2,Nat.mul_left_comm a T,Nat.mul_left_comm a 6] at u
  unfold Bill at v
  rw [Nat.mul_add T,Nat.mul_add T (r*q),Nat.mul_left_comm T 24,Nat.mul_left_comm T 3,
    Nat.mul_left_comm T 24]
  omega

theorem axisBound (h : Mixed A M) (i : Fin (d+1)) (k : Nat)
    (size : 2^k*total A (flag i) ≤ 17*3^k) :
    12*(2^k*extra A M i) + 2^d*(24*(2^k*(3*2^d+total A (flag i)))+
      3*save (17*3^k) (2^k*total A (flag i))) ≤
    2^d*((88+12*k)*(2^k*total A (flag i))+24*(2^k*(3*total M (flag i)+A.length))) := by
  have p : ∀ t, tally A t % 2=0 := fun t => by have := h t;omega
  have b := geometric k d (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];exact size)
  rw [LimeProfile.singles] at b
  exact payAxis _ _ _ _ _ _ _ _ (refined h i) _ b

theorem nine {L : List (Box 9)} (h : Double L) (bad : L.length < 512) (i : Fin 9) :
    61 ≤ total L (flag i) := by
  have m : Mixed L [] := fun x => by rw [h x];rfl
  apply Nat.le_of_not_gt;intro lt
  have t := axisBound (d:=8) m i 4 (by omega)
  rw [show total [] (flag i)=0 by rfl] at t
  unfold save at t
  omega

theorem nineCap {L : List (Box 9)} (h : Double L) (bad : L.length < 512) (i : Fin 9)
    (f : total L (flag i) = 61) :
    509 ≤ L.length ∧ extra (d:=8) L [] i ≤ 1333 := by
  have m : Mixed L [] := fun x => by rw [h x];rfl
  have t := axisBound (d:=8) m i 4 (by omega)
  rw [show total [] (flag i)=0 by rfl,f] at t
  unfold save at t
  omega

end Ternary.Opal
