import Ternary.IrisGapWindow
import Ternary.IrisGapBase

/-! Excluding any positive additive shortfall by an ordered mark budget. -/
namespace Ternary.IrisGap
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem aggregate (d t g n E l s q v w : Nat)
    (a : 576*d*s+20*d*d*(t*n)+81*v ≤
         72*d*q+160*d*(d*(t*t))+(20*d*d+162*d)*E+81*w+24*d*d*l)
    (f : 12*d*(t*t)+2*q ≤ 2*d*t*n)
    (m : 4*s = d*(t*t)) (e : n+g=8*t) (flow : w ≤ v) :
    52*d*d*(g*t) ≤ (20*d*d+162*d)*E+24*d*d*l := by
  have := Nat.mul_le_mul_left (36*d) f
  have := congrArg (fun r => 144*d*r) m
  have := congrArg (fun r => 52*d*d*t*r) e
  grind

theorem envelope (lo : Floor (d+2)) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=8*2^d) :
    52*d*d*(g*2^d) ≤ (20*d*d+162*d)*energy A M+24*d*d*tailCount d := by
  have a := census_mono 1 1 (fun x => localCost d (stars x) (qty A M x) (stars_le x))
  simp only [census_add,census_mul,census_const,quantity,show 1+3*1=4 by rfl] at a
  have f := faceBound lo h
  have m := (moments d).1
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a f m
  exact aggregate d (2^d) g _ _ _ _ _ _ _ a f m e (flow A M (F d))

private theorem five (d t g E l : Nat) (big : 300 ≤ d) (pos : 1 ≤ g)
    (a : 52*d*d*(g*t) ≤ (20*d*d+162*d)*E+24*d*d*l) (b : 40*l ≤ t) :
    5*g*t ≤ 2*E := by
  have p : 0 < d := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p p)
  have c := Nat.mul_le_mul_left (d*d) (Nat.le_trans b (Nat.le_mul_of_pos_left t pos))
  have k := Nat.mul_le_mul_right (d*E) big
  grind

theorem largeGap (lo : Floor (d+2)) (h : Mixed A M) (big : 300 ≤ d)
    {g : Nat} (pos : 1 ≤ g) (e : A.length+M.length+g=8*2^d) :
    2*(A.length+M.length)^2 + 5*g*2^d ≤ 2*(overlapMass A M + g*g) := by
  have := five d _ g _ _ big pos (envelope lo h e) (rareBound d big)
  have := identity A M e
  omega

theorem large (lo : Floor (d+2)) (h : Mixed A M) (big : 300 ≤ d)
    (lt : A.length+M.length < 8*2^d) :
    2*(A.length+M.length)^2+5*2^d ≤ 2*(overlapMass A M + 1) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have a : 1 ≤ g := by omega
  have m := largeGap lo h big a e.symm
  rcases Nat.le_total g (2^d) with l|l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have := Nat.mul_le_mul_left k l
    grind
  have v := variance lo h e.symm
  have : 3*2^d ≤ 3*d*g*g := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) (show 1 ≤ d by omega)) a
    have := Nat.mul_le_mul t l
    omega
  rw [Nat.pow_two]
  omega

theorem full (lo : Floor (d+2)) (h : Mixed A M) (big : 300 ≤ d)
    (near : 2*(overlapMass A M + 1) < 2*(A.length+M.length)^2+5*2^d) :
    8*2^d ≤ A.length+M.length :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (large lo h big lt) near

end Ternary.IrisGap
