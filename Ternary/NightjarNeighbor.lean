import Ternary.NightjarRadix

/-! Two real alternatives at an isolated positive bid force a lower neighbour with two positives. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

/-- At a zero summand on the upper vertex, at most one of the
two real letters can get a positive contribution. This requires
a positive at the lower vertex, regardless of other signs. -/
theorem gate (u : Fin 3) (s : Side) (p q : Fin 3) (hp : p ≠ u) (hq : q ≠ u)
    (pq : p ≠ q) (t : Int) (h : t * cell u s true = 0) :
    pos (t * s.hit p) + pos (t * s.hit q) ≤ pos (t * cell u s false) := by
  by_cases k : t = 0
  · simp [k,pos]
  have z : cell u s true = 0 := (Int.mul_eq_zero.mp h).resolve_left k
  have f : cell u s false = 1 ∧
      ((s.hit p = 0 ∧ s.hit q = 1) ∨ (s.hit p = 1 ∧ s.hit q = 0)) := by
    clear h k t
    cases s <;> rename_i a <;> revert a u p q <;> decide
  rw [f.1]
  rcases f.2 with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,pos]

def headways (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => pos (bid r m a))

theorem two_letters {A : List (Item d)} (i : Fin d) (e : axis m i = true)
    (z : ∀ b ∈ A, bid r m b = 0)
    (t : ∀ p, p ≠ axis r i → zsum A (offer r m i p) = 1) :
    2 ≤ headways A r (other m i) := by
  obtain ⟨p,q,hp,hq,pq⟩ := alt (axis r i)
  have u := has_pos (show 0 < zsum A (offer r m i p) by rw [t p hp];decide)
  have v := has_pos (show 0 < zsum A (offer r m i q) by rw [t q hq];decide)
  refine Nat.le_trans (Nat.add_le_add u v) ?_
  rw [← total_plus]
  apply total_le
  intro b j
  have y := z b j
  rw [bid_here r m i,e] at y
  rw [bid_there,e]
  exact gate _ _ _ _ hp hq pq _ y

theorem predecessor (h : Covers L) {A : List (Item d)} (g : Drop L a A)
    (z : ∀ b ∈ A, bid r m b = 0)
    (v : bid r m a = 2) (t : a.2 = false) :
    ∃ i, axis m i = true ∧ 2 ≤ headways L r (other m i) := by
  have p : raw r a.1 m = 2 := by simpa [bid,price,t] using v
  obtain ⟨i,e,k⟩ := bridge_axis _ (Or.inl p)
  have y : stub r m i a = 1 := by
    rw [bid_here r m i,e,k,(omitted _).2] at v
    omega
  refine ⟨i,e,?_⟩
  have offer_one (x) (hx : x ≠ axis r i) : zsum A (offer r m i x) = 1 := by
    have c := bond h r m i x
    rw [g.2] at c
    have l : offer r m i x a = 1 := by simp [offer,y,k,Side.hit,hx]
    omega
  have b := two_letters i e z offer_one
  unfold headways at *
  rw [g.1];omega

end Ternary.Nightjar
