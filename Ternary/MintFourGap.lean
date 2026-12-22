import Ternary.KiteIncidence
import Ternary.LimeHueConflict

/-! A pair with positive but subquarter common marking cannot participate
in a four-term binary relation except through repeated boxes. -/
namespace Ternary.MintFour
open Lower Chart CometCore CometInd Beacon SupportCode Active Active.Refine
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2100000
variable {d : Nat} {a b c e : Box d}

private theorem triangle (a b c : Box d) : dist a b ≤ dist a c + dist b c := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change (if a.1=b.1 then 0 else 1) + dist a.2 b.2 ≤
      (if a.1=c.1 then 0 else 1) + dist a.2 c.2 +
        ((if b.1=c.1 then 0 else 1) + dist b.2 c.2)
    have := ih a.2 b.2 c.2
    split <;> split <;> split <;> grind

private theorem discounted {r : Nat} {u v : Box d} (p : r ≤ dist u v) :
    2^r * jointSize u v ≤ 2^d :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) p))
    (pairDiscount u v)

theorem far (small : 4*jointSize a b < 2^d) (pos : 0 < jointSize a b) :
    3 ≤ dist a b := by
  have e := Kite.exactJoint a b pos
  apply Nat.le_of_not_gt;intro h
  have u := Nat.mul_le_mul_right (jointSize a b)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show dist a b ≤ 2 by omega))
  omega

theorem third (u : 3 ≤ dist a b) (na : a≠c) (nb : b≠c) :
    4*(jointSize a c + jointSize b c) ≤ 3*2^d := by
  have x : 1 ≤ dist a c := Nat.pos_of_ne_zero (fun h => na (JadeDist.zero h))
  have y : 1 ≤ dist b c := Nat.pos_of_ne_zero (fun h => nb (JadeDist.zero h))
  have := discounted x
  have := discounted y
  have := triangle a b c
  by_cases w : 2 ≤ dist a c
  · have := discounted w;omega
  have := discounted (show 2 ≤ dist b c by omega)
  omega

private theorem scalar (a b c e : Nat) (u : a ≤ 1) (v : b ≤ 1)
    (h : (a+(b+(c+e)))%2=0) :
    a+b ≤ 2*(a*b)+(a*c+b*c)+(a*e+b*e) := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp <;> omega

theorem cross (p : ∀ t, tally [a,b,c,e] t % 2 = 0) :
    2*2^d ≤ 2*jointSize a b+(jointSize a c+jointSize b c)+(jointSize a e+jointSize b e) := by
  have atX (x : Window d) : oddHit x a+oddHit x b ≤
      2*(oddHit x a*oddHit x b)+(oddHit x a*oddHit x c+oddHit x b*oddHit x c)+
      (oddHit x a*oddHit x e+oddHit x b*oddHit x e) := by
    have h : count [a,b,c,e] x %2=0 := (totalMod _ _).trans (FlareCut.evenTotal p x)
    simp only [count,total_cons,total_nil,Nat.add_zero] at h
    exact scalar _ _ _ _ (by unfold oddHit;omega) (by unfold oddHit;omega) h
  have u := census_mono 1 1 atX
  simp only [census_add,census_mul,odd_count] at u
  rw [Nat.two_mul]
  exact u

theorem repeatBox (p : ∀ t, tally [a,b,c,e] t % 2 = 0)
    (small : 4*jointSize a b < 2^d) (pos : 0 < jointSize a b) :
    a=c ∨ b=c ∨ a=e ∨ b=e := by
  have h := far small pos
  have := cross p
  apply Classical.byContradiction;intro ne
  have := third h (c:=c) (fun t => ne (.inl t)) (fun t => ne (.inr (.inl t)))
  have := third h (c:=e) (fun t => ne (.inr (.inr (.inl t)))) (fun t => ne (.inr (.inr (.inr t))))
  omega

end Ternary.MintFour
