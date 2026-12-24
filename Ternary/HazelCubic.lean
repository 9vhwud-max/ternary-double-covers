import Ternary.HazelFourth

/-! Fourth-rank consequences at the two third-rank equality thresholds. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {n : Nat} {A : List (Box (n+1))}

theorem always (n : Nat) : Admissible n (10*n) := by unfold Admissible rate; omega

theorem nine_cubic (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) (t : C A 3 = n*(n-1)) :
    (3*n+5)*(n*(n-1)) ≤ 16*C A 4 := by
  have p := nine_transfer hd h (always n) a b c
  have q : 2*rate n (10*n) + 5*n + 1 = 2*(rate n (10*n)+(n-2)) + (3*n+5) := by omega
  rw [q,t,Nat.add_mul] at p
  omega

theorem six_cubic (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 6) (b : C A 1 = 0) (c : C A 2 = 0) (t : C A 3 = (n+1)*n) :
    3*(n-2)*((n+1)*n) ≤ 16*C A 4 := by
  have p := six_transfer hd h (always n) a b c
  have q : 2*rate n (10*n) + 5*(n-2) = 2*(rate n (10*n)+(n-2)) + 3*(n-2) := by omega
  rw [q,t,Nat.add_mul] at p
  omega

theorem mod32 (h : Double L) :
    (C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3 + 16*C L 4) % 32 = (2*3^d) % 32 := by
  rw [← volume h]
  clear h
  unfold C
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total_cons]
    match pairs x with
    | 0 => simp; omega
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | 4 => simp; omega
    | n+5 => simp [Nat.pow_add]; omega

theorem eight {B : List (Box 8)} (h : Double B)
    (a : C B 0 = 0) (b : C B 1 = 9) (c : C B 2 = 0) (t : C B 3 = 42) :
    70 ≤ C B 4 := by
  have p := nine_cubic (n:=7) (by decide) h a b c t
  change 1092 ≤ 16*C B 4 at p
  have r := mod32 h
  rw [a,b,c,t] at r
  change (354 + 16*C B 4) % 32 = 2 at r; omega

theorem nine {B : List (Box 9)} (h : Double B)
    (a : C B 0 = 6) (b : C B 1 = 0) (c : C B 2 = 0) (t : C B 3 = 72) :
    82 ≤ C B 4 := by
  have p := six_cubic (n:=8) (by decide) h a b c t
  change 1296 ≤ 16*C B 4 at p
  have r := mod32 h
  rw [a,b,c,t] at r
  change (582 + 16*C B 4) % 32 = 6 at r; omega

theorem ten {B : List (Box 10)} (h : Double B)
    (a : C B 0 = 0) (b : C B 1 = 9) (c : C B 2 = 0) (t : C B 3 = 72) :
    144 ≤ C B 4 := by
  have p := nine_cubic (n:=9) (by decide) h a b c t
  change 2304 ≤ 16*C B 4 at p; omega

end Ternary.Hazel
