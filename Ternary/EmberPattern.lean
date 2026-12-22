import Ternary.EmberPatternWide
/-! A dual combination retaining both terms in the variable-width
projection. No conjectural lower-dimensional assumption is used. -/
namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 2500000
variable {d n : Nat}

private theorem growth (n : Nat) :
    3*4^n ≤ (2^n+2)*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e := Nat.mul_le_mul_right (3^n) (Nat.two_pow_pos n)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    grind

theorem uniform (n : Nat) {A M : List (Box (d+3+n))}
    (h : Mixed A M) (p : band (d:=d) 2 n A) (q : band (d:=d) 1 n M) :
    9*2^(d+n) ≤ A.length+M.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  apply Nat.le_trans _ (amplify n h p q)
  have e := Nat.mul_le_mul_right (3*2^d) (growth n)
  rw [show 4^n=2^n*2^n by rw [←Nat.mul_pow]] at e
  rw [Nat.pow_add,Nat.pow_succ]
  grind

private theorem room (n : Nat) (p : 1 ≤ n) : 18*3^n ≤ 16*4^n := by
  induction p with
  | refl => decide
  | @step i p ih => rw [Nat.pow_succ,Nat.pow_succ];omega

/-- Price of an arbitrary residual at width n+3. -/
theorem dual {A S M : List (Box (d+3+n))}
    (h : Mixed (A++S) M) (p : band (d:=d) 2 n A) (hn : 1 ≤ n) :
    12*3^n*2^n*2^(d+3+n) + 12*3^n*chargeBand (d:=d) n S M ≤
      12*3^n*2^n*A.length + 16*4^n*chargeBand (d:=d) n S M := by
  obtain ⟨u,v⟩ := allBands (d:=d) n h p
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (room n hn)
  have a := Nat.mul_le_mul_left (6*3^n) u
  have b := Nat.mul_le_mul_left z v
  have c := congrArg (· * (6*3^n*2^d)) e
  have f := congrArg (· * chargeBand (d:=d) n S M) e
  have g := congrArg (· * (96*3^n*2^d)) (show 4^n=2^n*2^n by rw [←Nat.mul_pow])
  rw [Nat.pow_add,Nat.pow_add]
  grind

theorem average {A S M : List (Box (d+3+n))}
    (h : Mixed (A++S) M) (p : band (d:=d) 2 n A) (hn : 1 ≤ n)
    (u : 16*4^n*chargeBand (d:=d) n S M ≤
       12*3^n*(chargeBand (d:=d) n S M + 2^n*(S.length+M.length))) :
    2^(d+3+n) ≤ (A++S).length+M.length := by
  have e := dual h p hn
  have v : 0 < 12*3^n*2^n := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.two_pow_pos n)
  apply Nat.le_of_mul_le_mul_left _ v
  rw [List.length_append]
  grind

private theorem pointCap (n : Nat) (b : Box (d+3+n)) (p : same (d:=d) 1 n b) (m : Bool) :
    unit (d:=d) m n b ≤ 2+d := by
  induction n with
  | zero =>
    rw [same] at p
    have := pairs_le (tail b)
    rw [unit,prefixSize,p.1,p.2.1,p.2.2]
    split <;> omega
  | succ n ih =>
    rw [same] at p
    rw [unit,p.1,Nat.one_mul]
    exact ih _ p.2

/-- A concrete all-dimension width/remaining-dimension tradeoff. -/
theorem pure {A S M : List (Box (d+3+n))}
    (h : Mixed (A++S) M) (p : band (d:=d) 2 n A)
    (q : band (d:=d) 1 n S) (r : band (d:=d) 1 n M) (hn : 1 ≤ n)
    (u : 16*4^n*(2+d) ≤ 12*3^n*(2+d+2^n)) :
    2^(d+3+n) ≤ (A++S).length+M.length := by
  apply average h p hn
  let D := S.length+M.length
  have cap : chargeBand (d:=d) n S M ≤ (2+d)*D := by
    have a := total_le S (unit (d:=d) false n) (fun _ => 2+d)
      (fun b t => pointCap n b (q b t) false)
    have b := total_le M (unit (d:=d) true n) (fun _ => 2+d)
      (fun b t => pointCap n b (r b t) true)
    rw [total_const] at a b
    unfold D chargeBand
    rw [Nat.mul_add];omega
  have w := Nat.mul_le_mul_right D u
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (room n hn)
  have a := Nat.mul_le_mul_left (6*3^n+z) cap
  rw [e] at w ⊢
  unfold D at *
  grind

end Ternary.EmberPattern
