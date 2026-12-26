import Ternary.NightjarToll

/-! A local surplus rule that allows arbitrarily many overlapping exceptional faces. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem spend (h : Covers L) (r : Point d) (m : Word Bool d) :
    1 + small L r m ≤
      3*gap L r m + 2*toll (gap L r) m + rev L r m + 2*subsidy L r m := by
  have u := small_le L r m
  have v := head_ge h r m
  by_cases p : headways L r m = 1
  · obtain ⟨a,ha,b⟩ := live (show 0 < zsum L (bid r m) by rw [bid_total h];decide)
    obtain ⟨A,g⟩ := take_one ha
    have e : headways A r m = 0 := by
      unfold headways at *
      rw [g.1,show pos (bid r m a) = 1 from ite_eq_left b] at p
      omega
    by_cases k : bid r m a ≤ 2
    · have := unique_pay h g e b k
      omega
    · have := big_pay h g e (Int.lt_of_not_ge k)
      omega
  · unfold gap;omega

def Pure (L : List (Item d)) := ∀ a ∈ L, a.2 = false

def Bare (L : List (Item d)) (r : Point d) :=
  ∀ a ∈ L, Root.agreement r a.1 = 0

theorem no_grant (p : Pure L) (r : Point d) (m : Word Bool d) :
    subsidy L r m = 0 := by
  apply vanish
  intro a h
  simp [p a h]

theorem no_debt (g : Bare L r) (m : Word Bool d) : rev L r m = 0 := by
  apply vanish
  intro a h
  have := clean_bid (g a h) m
  unfold low;split <;> omega

theorem spend_bare (h : Covers L) (p : Pure L) (g : Bare L r) (m : Word Bool d) :
    1 ≤ gap L r m + toll (gap L r) m := by
  have v := head_ge h r m
  by_cases b : headways L r m = 1
  · obtain ⟨a,ha,k⟩ := live (show 0 < zsum L (bid r m) by rw [bid_total h];decide)
    obtain ⟨A,u⟩ := take_one ha
    have e : headways A r m = 0 := by
      unfold headways at *
      rw [u.1,show pos (bid r m a) = 1 from ite_eq_left k] at b
      omega
    have w := zsum_member (fun z j => clean_bid (g z j) m) ha
    rw [bid_total h] at w
    have t := unique_pay h u e k w
    rw [no_grant p] at t
    omega
  · unfold gap; omega

end Ternary.Nightjar
