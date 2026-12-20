import Ternary.Tilt
import Ternary.SupportCodeCount

/-! Explicit tradeoffs between size and the number of binary signatures.
All constants are certified as integers. -/
namespace Ternary.Projection
set_option exponentiation.threshold 2048

variable {d : Nat} {L R : List (Box d)} {p : Query d}

def t4 : Tilt 4 :=
  ⟨10000000,48647573,71352427,50731673,55326474,
    by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

def t16 : Tilt 16 :=
  ⟨10000000,57343573,62656427,57496525,58585877,
    by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

def t256 : Tilt 256 :=
  ⟨10000000,59837323,60162677,59837955,59905413,
    by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem diversity_four (hd : Double L) (hr : Represents p L R) :
    6^size p * (2^d)^4 ≤ 5^size p * (d+1)^5 * L.length^4 * R.length :=
  t4.bound (a:=6) (b:=5) (by decide) (by decide +kernel) hd hr

theorem diversity_sixteen (hd : Double L) (hr : Represents p L R) :
    123^size p * (2^d)^16 ≤ 100^size p * (d+1)^17 * L.length^16 * R.length :=
  t16.bound (a:=123) (b:=100) (by decide) (by decide +kernel) hd hr

theorem diversity (hd : Double L) (hr : Represents p L R) :
    31^size p * (2^d)^256 ≤ 25^size p * (d+1)^257 * L.length^256 * R.length :=
  t256.bound (a:=31) (b:=25) (by decide) (by decide +kernel) hd hr

private theorem cancel {a b n : Nat} (hl : L.length ≤ 2^d)
    (h : a * (2^d)^n ≤ b * L.length^n * R.length) : a ≤ b * R.length := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos (show 0<2 by decide) (n:=d)) (n:=n))
  rw [Nat.mul_right_comm b R.length]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

theorem many (hd : Double L) (hr : Represents p L R) (hl : L.length ≤ 2^d) :
    31^size p ≤ 25^size p * (d+1)^257 * R.length := cancel hl (diversity hd hr)

theorem strict_four (hd : Double L) (hr : Represents p L R)
    (hs : 5^size p * (d+1)^5 * R.length < 6^size p) : 2^d < L.length :=
  Nat.lt_of_not_le (fun h => Nat.not_le_of_lt hs (cancel h (diversity_four hd hr)))

private theorem growth (h : 1024 ≤ d) : (d+1)^5 * 23^d < 24^d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let d := 1024 + n
    change (d+2)^5 * 23^(d+1) < 24^(d+1)
    change (d+1)^5 * 23^d < 24^d at ih
    have step : (d+2)^5*23 ≤ (d+1)^5*24 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (1000:Nat)^5 by decide)
      rw [← Nat.mul_assoc, ← Nat.mul_pow]
      have e := Nat.pow_le_pow_left (show 1000*(d+2) ≤ 1001*(d+1) by omega) 5
      apply Nat.le_trans (Nat.mul_le_mul_right 23 e)
      rw [Nat.mul_pow]
      have w := Nat.mul_le_mul_right ((d+1)^5) (show (1001:Nat)^5*23 ≤ 1000^5*24 by decide)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans w (Nat.le_of_eq (by ac_rfl)))
    rw [Nat.pow_succ 23,Nat.pow_succ 24,← Nat.mul_assoc,Nat.mul_right_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ step)
      (by rw [Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right ih (by decide))

/-- An explicit dimension threshold valid for every full query. -/
theorem threshold (hd : Double L) (hr : Represents p L R) (hp : size p = d)
    (hn : 1024 ≤ d) (hs : 20^d * R.length ≤ 23^d) : 2^d < L.length := by
  apply strict_four hd hr
  rw [hp]
  apply Nat.lt_of_mul_lt_mul_left (a:=4^d)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow,
      Nat.mul_comm (20^d),Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) (growth hn)

def stars : (d : Nat) → Query d
  | 0 => ()
  | d+1 => (some none, stars d)

theorem stars_size (d : Nat) : size (stars d) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [stars,size,ih]

theorem stars_eq (b r : Box d) :
    signature (stars d) b = signature (stars d) r ↔ SupportCode.support b = SupportCode.support r := by
  induction d with
  | zero => simp [signature,SupportCode.support]
  | succ d ih =>
    have e : bit (some none) b.1 = bit (some none) r.1 ↔
        SupportCode.pairBit b.1 = SupportCode.pairBit r.1 := by
      cases b.1 <;> cases r.1 <;> decide +revert
    change (bit (some none) b.1, signature (stars d) b.2) =
      (bit (some none) r.1, signature (stars d) r.2) ↔
      (SupportCode.pairBit b.1, SupportCode.support b.2) = (SupportCode.pairBit r.1, SupportCode.support r.2)
    rw [Prod.mk.injEq,Prod.mk.injEq,e,ih]

/-- Only the number of pair supports is restricted: no hypothesis on
their span, distances, minimality, or on the letters of any side. -/
theorem pair_threshold (hd : Double L)
    (hr : ∀ b ∈ L, ∃ r ∈ R, SupportCode.support b = SupportCode.support r)
    (hn : 1024 ≤ d) (hs : 20^d * R.length ≤ 23^d) : 2^d < L.length := by
  apply threshold hd _ (stars_size d) hn hs
  intro b hb
  obtain ⟨r,h,e⟩ := hr b hb
  exact ⟨r,h,(stars_eq b r).mpr e⟩

end Ternary.Projection
