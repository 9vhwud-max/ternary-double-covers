import Ternary.JadeSliceLinear
import Ternary.JadeSliceCuts

/-! Keep the improved first moment in the second-digit argument.
A single merger counts, even when the conjectured deficit is just one. -/
namespace Ternary.JadeSlice
open Lower Chart SupportCode Active DawnMix EmberPattern FlarePick GaleTie HaloClip IrisGap IrisDigits
set_option maxHeartbeats 3400000
variable {d : Nat} {A M : List (Box (d+3))} {r : Fin d → Fin 3 → Nat}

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

private theorem account (d t n g y P s v o c r : Nat) (e : n+g=8*t)
    (m : 4*s=d*(t*t)) (w : 12*d*(t*t)+t*r+2*v ≤ 2*d*t*n)
    (h : (32*y)*s + (d*y)*(t*n) ≤ (4*y)*v + (8*d*y)*(t*t)+(d*y+y*y)*P+o+(2*y)*c)
    (b : o ≤ 2*d*P) (a : c ≤ 32*P) :
    (3*d*g+2*r)*y*t ≤ (d*y+64*y+y*y+2*d)*P := by
  have := Nat.mul_le_mul_left (2*y) w
  have := Nat.mul_le_mul_left (2*y) a
  have := congrArg (fun z => 8*y*z) m
  have := congrArg (fun z => 3*d*y*t*z) e
  grind

theorem envelope (lo : Floor (d+2)) (h : Mixed A M) (pos : 0 < d)
    (good : Valid A M r) {g : Nat} (e : A.length+M.length+g=8*2^d) (y : Nat) :
    (3*d*g+2*savings r)*y*2^d ≤ (d*y+64*y+y*y+2*d)*IrisGap.energy A M := by
  let L := (A++M).map tail
  have eq (x : Window d) : count L x = qty A M x := by
    simp [L,count,qty,data,EmberPattern.marked,total,Function.comp_def,tailVol,oddHit]
  have a := highTail L pos
  have b := Nat.le_trans (lowSquare L) (Nat.mul_le_mul_left _ (lowCost L))
  simp only [IrisDigits.pay,eq] at a b
  have z := census_mono 1 1 (fun x => price d (stars x) (qty A M x) y (stars_le x))
  rw [census_add,census_mul,census_mul,quantity,census_add,census_add,census_add,census_add,
    census_mul,census_const,census_mul 1 1 (d*y+y*y),census_mul 1 1 (2*y)] at z
  have w := moment lo h good
  have m := (moments d).1
  rw [show 1+3*1=4 by rfl] at z
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at z w m
  exact account d _ _ _ _ _ _ _ _ _ _ e m w z b a


theorem improved (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (good : Valid A M r) {g : Nat} (e : A.length+M.length+g=8*2^d) :
    30*d*(A.length+M.length)^2 + (87*d*g+58*savings r)*2^d ≤
    30*d*(overlapMass A M+g*g) := by
  have z := envelope lo h (by omega) good e 150
  have l : (87*d*g+58*savings r)*2^d ≤ 30*d*IrisGap.energy A M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 150 by decide)
    have := Nat.mul_le_mul_right (IrisGap.energy A M) big
    have := Nat.mul_le_mul_left 29 z
    grind
  have := congrArg (fun z => 30*d*z) (identity A M e)
  rw [Nat.mul_add (30*d)] at this
  omega

theorem oneUnit (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (good : Valid A M r) (lt : A.length+M.length < 8*2^d) :
    30*d*(A.length+M.length)^2 + (87*d+58*savings r)*2^d ≤
    30*d*(overlapMass A M+1) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have l := (cap lo h (by omega) good e.symm).2
  have m := improved lo h big good e.symm
  have p : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ d by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
  have t := Nat.mul_le_mul_left (d*k) (show 30*(1+k+1) ≤ 87*2^d by omega)
  grind

theorem full (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (good : Valid A M r)
    (near : 30*d*(overlapMass A M+1) <
      30*d*(A.length+M.length)^2+(87*d+58*savings r)*2^d) :
    8*2^d ≤ A.length+M.length :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (oneUnit lo h big good lt) near

theorem repeatCost (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (lt : A.length+M.length < 8*2^d) :
    30*d*(A.length+M.length)^2 + (87*d+58*savings (duos A))*2^d ≤
    30*d*(overlapMass A M+1) := oneUnit lo h big (automatic h) lt

theorem triple (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (good : Valid A M r) (enough : 3*d ≤ 58*savings r)
    (lt : A.length+M.length < 8*2^d) :
    (A.length+M.length)^2 + 3*2^d ≤ overlapMass A M+1 := by
  have t := oneUnit lo h big good lt
  have := Nat.mul_le_mul_right (2^d) enough
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 30*d by omega)
  grind

end Ternary.JadeSlice
