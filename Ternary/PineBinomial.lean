import Init

/-! Integer binomial estimates for the two possible signs of 2k-d.
The fourth- and fifth-order remainders have one sign; no real logarithms. -/
namespace Ternary.Chart.Pine
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def up (q n : Nat) : Nat :=
  24*q^4+24*n*q^3+12*n^2*q^2+(4*n^3+8*n)*q+n^4+11*n^2
def upLoss (q n : Nat) : Nat :=
  12*n*q^2+12*n^2*q+6*n^3+6*n

def down (q n : Nat) : Nat :=
  120*q^5+60*n^2*q^3+60*n^2*q^2+(5*n^4+55*n^2)*q+10*n^4+50*n^2
def downLoss (q n : Nat) : Nat :=
  120*n*q^4+60*n*q^3+(20*n^3+40*n)*q^2+(30*n^3+30*n)*q+n^5+35*n^3+24*n

private theorem up_step (q n : Nat) :
    q * up q (n+1) + (q+1) * upLoss q n ≤
      (q+1)*up q n + q * upLoss q (n+1) := by
  have hn : 6*n^3+6*n ≤ n^4+11*n^2 := by
    match n with
    | 0 | 1 | 2 => decide
    | m + 3 => grind
  unfold up upLoss
  grind

private theorem down_step (q n : Nat) :
    (q+1)*down (q+1) (n+1) + q * downLoss (q+1) n ≤
      q * down (q+1) n + (q+1)*downLoss (q+1) (n+1) := by
  have hn : 10*n^4+50*n^2 ≤ n^5+35*n^3+24*n := by
    match n with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => grind
  unfold down downLoss
  grind

private theorem telescope {x y c : Nat} (f g : Nat → Nat) (h0 : f 0 ≤ g 0 + c)
    (step : ∀ n, x*f (n+1) + y*g n ≤ y*f n + x*g (n+1)) (n : Nat) :
    f n*x^n ≤ g n*x^n+c*y^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hs := Nat.mul_le_mul_right (x^n) (step n)
    have ht := Nat.mul_le_mul_right y ih
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

theorem forward {q a b n : Nat} (hq : 0 < q)
    (h : a*(24*q^4) + b*upLoss q n ≤ b*up q n) :
    a*q^n ≤ b*(q+1)^n := by
  have hs := telescope (x:=q) (y:=q+1) (c:=24*q^4)
    (up q) (upLoss q) (by simp [up,upLoss]) (up_step q) n
  have hu := Nat.mul_le_mul_left b hs
  have ht := Nat.mul_le_mul_right (q^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 24*q^4 from Nat.mul_pos (by omega) (Nat.pow_pos hq))
  grind

theorem backward {q a b n : Nat}
    (h : a*(120*(q+1)^5) + b*downLoss (q+1) n ≤ b*down (q+1) n) :
    a*(q+1)^n ≤ b*q^n := by
  have hs := telescope (x:=q+1) (y:=q) (c:=120*(q+1)^5)
    (down (q+1)) (downLoss (q+1)) (by simp [down,downLoss]) (down_step q) n
  have hu := Nat.mul_le_mul_left b hs
  have ht := Nat.mul_le_mul_right ((q+1)^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 120*(q+1)^5 from Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  grind

/-- Discard no more than the terms of degree ≥ 2 in (a+1)^r. -/
private theorem bernoulli (a r : Nat) : (a+r)*a^r ≤ a*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((a+(r+1))*a)*a^r := by ac_rfl
      _ ≤ (a+r)*(a+1)*a^r := Nat.mul_le_mul_right _ (by grind)
      _ = (a+r)*a^r*(a+1) := by ac_rfl
      _ ≤ a*(a+1)^r*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- The integer tangent bound for r paired factors. -/
theorem pine_paired {q r x y : Nat} (hq : 0 < q)
    (h : x * (q*(q+2)) ≤ y * (q*(q+2)+r)) :
    x*(q*(q+2))^r ≤ y*(q+1)^(2*r) := by
  let a := q*(q+2)
  have ha : 0 < a := Nat.mul_pos hq (by omega)
  rw [Nat.pow_mul, show (q+1)^2 = a+1 by unfold a; grind]
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = x*a*a^r := by unfold a; ac_rfl
    _ ≤ y*(a+r)*a^r := Nat.mul_le_mul_right _ h
    _ = y*((a+r)*a^r) := by ac_rfl
    _ ≤ y*(a*(a+1)^r) := Nat.mul_le_mul_left _ (bernoulli a r)
    _ = _ := by ac_rfl

end Ternary.Chart.Pine
