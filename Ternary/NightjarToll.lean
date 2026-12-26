import Ternary.NightjarNeighbor

/-! Charge a unique positive: either a doubled side, a price-two mask, or a small negative. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def gap (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  headways L r m - 1

def toll (f : Word Bool d → Nat) (m : Word Bool d) :=
  sumI (fun i => if axis m i then f (other m i) else 0)

def small (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => low (bid r m a))

def rev (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => low (-bid r m a))

def subsidy (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => if a.2 then low (bid r m a) else 0)

theorem head_ge (h : Covers L) (r : Point d) (m : Word Bool d) :
    1 ≤ headways L r m :=
  has_pos (show 0 < zsum L (bid r m) by rw [bid_total h];decide)

theorem small_le (L : List (Item d)) (r : Point d) (m : Word Bool d) :
    small L r m ≤ headways L r m := total_le _ _ _ (fun _ _ => low_le _)

theorem unique_pay (h : Covers L) {A : List (Item d)} (g : Drop L a A)
    (p : headways A r m = 0) (v : 0 < bid r m a) (k : bid r m a ≤ 2) :
    1 ≤ toll (gap L r) m + subsidy L r m := by
  have w := bid_total h r m
  rw [g.2] at w
  have y : zsum A (bid r m) ≤ 0 := nonpos p
  have b : bid r m a = 2 := by omega
  have z : ∀ c ∈ A, bid r m c = 0 := zeros (by omega) p
  cases t : a.2 with
  | true =>
    rw [subsidy,g.1,t,b]
    simp [low];omega
  | false =>
    obtain ⟨i,e,u⟩ := predecessor h g z b t
    have c := sumI_ge (fun j => if axis m j then gap L r (other m j) else 0) i
    rw [e,ite_eq_left rfl] at c
    unfold toll gap at *
    omega

theorem big_pay {A : List (Item d)} (h : Covers L) (g : Drop L a A)
    (p : headways A r m = 0) (k : 2 < bid r m a) :
    small L r m = 0 ∧ 1 ≤ rev L r m := by
  have w := bid_total h r m
  rw [g.2] at w
  have z := bid_binary r m a
  have s : small A r m = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (small_le _ _ _) (Nat.le_of_eq p))
  constructor
  · unfold small at *
    rw [g.1,s]
    unfold low
    split <;> omega
  · by_cases e : rev A r m = 0
    · have f := residue A r m p e
      omega
    · unfold rev at *
      rw [g.1];omega

end Ternary.Nightjar
