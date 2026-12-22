import Ternary.IrisCarry

/-! The additive coefficient tends to three. -/
namespace Ternary.IrisDigits
open Lower Chart SupportCode Active DawnMix EmberPattern FlarePick GaleTie HaloClip IrisGap
set_option maxHeartbeats 3400000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem price (d s q y : Nat) (l : s ≤ d) :
    (32*y)*s + (d*y)*q ≤ (4*y)*(s*q) + 8*d*y + (d*y+y*y)*err q +
      F d s*F d s*(q%2) + (2*y)*(G d s*digit q) := by
  have := Nat.mul_le_mul_left y l
  have a := doubleProd y (F d s)
  have b := Nat.mul_le_mul_left y (show 2*s ≤ d+F d s by unfold F;omega)
  have c := Nat.mul_le_mul_left y (show 4*s ≤ 3*d+G d s by unfold G;omega)
  by_cases e : q < 9
  · rcases (show q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [err,digit] <;> grind
  have z : q ≤ 8+err q := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9≤q by omega)
    simp only [err,Nat.add_mul,Nat.mul_add];omega
  have := Nat.mul_le_mul_left (d*y) z
  have := Nat.mul_le_mul_left (s*y) (show 8 ≤ q by omega)
  grind

private theorem account (d t n g y P s v o c : Nat) (e : n+g=8*t)
    (m : 4*s=d*(t*t)) (w : 12*d*(t*t)+2*v ≤ 2*d*t*n)
    (h : (32*y)*s + (d*y)*(t*n) ≤ (4*y)*v + (8*d*y)*(t*t)+(d*y+y*y)*P+o+(2*y)*c)
    (b : o ≤ 2*d*P) (a : c ≤ 32*P) :
    3*d*y*(g*t) ≤ (d*y+64*y+y*y+2*d)*P := by
  have := Nat.mul_le_mul_left (2*y) w
  have := Nat.mul_le_mul_left (2*y) a
  have := congrArg (fun z => 8*y*z) m
  have := congrArg (fun z => 3*d*y*t*z) e
  grind

theorem envelope (lo : Floor (d+2)) (h : Mixed A M) (pos : 0 < d)
    {g : Nat} (e : A.length+M.length+g=8*2^d) (y : Nat) :
    3*d*y*(g*2^d) ≤ (d*y+64*y+y*y+2*d)*IrisGap.energy A M := by
  let L := (A++M).map tail
  have eq (x : Window d) : count L x = qty A M x := by
    simp [L,count,qty,data,EmberPattern.marked,total,Function.comp_def,tailVol,oddHit]
  have a := highTail L pos
  have b := Nat.le_trans (lowSquare L) (Nat.mul_le_mul_left _ (lowCost L))
  simp only [pay,eq] at a b
  have z := census_mono 1 1 (fun x => price d (stars x) (qty A M x) y (stars_le x))
  rw [census_add,census_mul,census_mul,quantity,census_add,census_add,census_add,census_add,
    census_mul,census_const,census_mul 1 1 (d*y+y*y),census_mul 1 1 (2*y)] at z
  have w := faceBound lo h
  have m := (moments d).1
  rw [show 1+3*1=4 by rfl] at z
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at z w m
  exact account d _ _ _ _ _ _ _ _ _ e m w z b a

theorem improved (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    {g : Nat} (e : A.length+M.length+g=8*2^d) :
    10*(A.length+M.length)^2 + 29*(g*2^d) ≤ 10*(overlapMass A M + g*g) := by
  have z := envelope lo h (by omega) e 150
  have l : 29*(g*2^d) ≤ 10*IrisGap.energy A M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*d*150 by omega)
    have := Nat.mul_le_mul_right (IrisGap.energy A M) big
    have := Nat.mul_le_mul_left 29 z
    grind
  have := identity A M e
  omega

theorem oneUnit (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (lt : A.length+M.length < 8*2^d) :
    10*(A.length+M.length)^2 + 29*2^d ≤ 10*(overlapMass A M + 1) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have a : 1 ≤ g := by omega
  rcases Nat.le_total g (2^d) with l|l
  · have t := improved lo h big e.symm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have := Nat.mul_le_mul_left k l
    grind
  have z := variance lo h e.symm
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) (show 1 ≤ d by omega)) a
  have := Nat.mul_le_mul this l
  rw [Nat.pow_two]
  omega

theorem full (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (near : 10*(overlapMass A M+1) < 10*(A.length+M.length)^2+29*2^d) :
    8*2^d ≤ A.length+M.length :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (oneUnit lo h big lt) near

end Ternary.IrisDigits
