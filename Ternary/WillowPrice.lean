import Ternary.WillowGrid

/-! An occurrence inequality for a full row and two columns. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Test := Nat → Nat → Nat → Nat

def micro (j k : Nat) := if k=1 then 1-j else if k=2 then 1 else 0

def pay : Test := fun t j k =>
  2*(t+2*j) + (1-t)*(1-j)*(1-micro j k) + 2*(1+t)*micro j k -
  (if k=1 then 2*t*j else 0)

def high : Test := fun s j k => if k=4 then s*j else 0
def bad : Test := fun s j k => if k=1 then (1-s)*j else 0

def fee (g : Test) (s t j : I) (x : Box 6) :=
  g (bit x t) (bit x j) (pairs x - (bit x s+bit x t))

def evaluate (g : Test) :=
  Violet.seven (fun a b c t j => g t j (a+b+c+j))

theorem evaluate_main {L : List (Box 6)} {s t j : I} {u : Letter}
    (d : Place L s u t (.main j)) (g : Test) :
    cutFee L s u (fee g s t j) = evaluate g := by
  cases d with
  | @main a b c j f =>
    have e (x : Box 6) : pairs x - (bit x s+bit x t) =
        bit x a+bit x b+bit x c+bit x j := by
      have := f.sep.mass x
      omega
    simp only [cutFee,fee,e]
    exact f.cost (fun a b c i j => g i j (a+b+c+j))

theorem letter_mass {v w : Letter} (ne : v ≠ w) (l : Side) :
    isPair l ≤ l.hit v + l.hit w ∧ l.hit v + l.hit w ≤ 1+isPair l := by
  have g : ∀ v w : Fin 3, v ≠ w → ∀ u : Fin 3,
      (isPair (.one u) ≤ (Side.one u).hit v + (Side.one u).hit w ∧
       (Side.one u).hit v + (Side.one u).hit w ≤ 1+isPair (.one u)) ∧
      (isPair (.omitOne u) ≤ (Side.omitOne u).hit v + (Side.omitOne u).hit w ∧
       (Side.omitOne u).hit v + (Side.omitOne u).hit w ≤ 1+isPair (.omitOne u)) := by
    decide +kernel
  cases l with
  | one u => exact (g v w ne u).1
  | omitOne u => exact (g v w ne u).2

/-- Joint certificate. The second direction has only two paid letters.
A surcharge on a forbidden pattern allows the inequality on *every* box. -/
theorem price_one {s t j r : Nat} (k : Nat) (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hj : j=0 ∨ j=1) (lower : t ≤ r) (upper : r ≤ 1+t) :
    2*((1+s)+(1+t)+2*(1+j)) + 2*((1+t)*micro j k) + 2*(r*high s j k) ≤
      8+(1+s)*pay t j k + 2*(r*bad s j k) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals
    simp only [micro,pay,high,bad]
    by_cases a : k=1
    · simp [a] <;> omega
    by_cases b : k=2
    · simp [b] <;> omega
    by_cases c : k=4
    · simp [c] <;> omega
    simp [a,b,c] <;> omega

end Ternary.Willow
