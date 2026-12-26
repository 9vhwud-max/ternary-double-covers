import Ternary.GannetFace

/-! The divisibility cost of occupying all free directions of a negative face. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}

/-- A regular bidder taking both nonroot letters in every free
coordinate of b must have a large coefficient. -/
theorem powered (h : ∀ i, Free r b i →
    axis m i=true ∧ axis c i=.omitOne (axis r i)) :
    ∃ n : Int, raw r c m = 2^Root.agreement r b * n := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨n,hn⟩ := ih (r:=r.2) (b:=b.2) (c:=c.2) (m:=m.2)
      (fun i hi => h i.succ hi)
    rw [Root.agreement,raw_cons,hn]
    by_cases e : b.1=.one r.1
    · have ht : m.1=true ∧ c.1=.omitOne r.1 := h 0 e
      refine ⟨n,?_⟩
      rw [ite_eq_left e,ht.1,ht.2,(omitted r.1).2,Int.pow_succ]
      ac_rfl
    refine ⟨cell r.1 c.1 m.1*n,?_⟩
    rw [ite_eq_right e]
    ac_rfl

theorem only_one {u : Item d} (hn : bid r m a<0)
    (h : ∀ i, Free r a.1 i →
      axis m i=true ∧ axis u.1 i=.omitOne (axis r i))
    (hu : 0<bid r m u) (hc : bid r m u≤4) :
    Root.agreement r a.1 = 1 := by
  have he : Root.agreement r a.1 ≠ 0 := by
    intro hz
    have := clean_bid hz m
    omega
  have hs : Root.agreement r a.1 ≠ 2 := by
    intro hz
    have hp := pass (fun i hi => (h i hi).1)
    rw [hz,show (-1 : Int)^2=1 by decide,Int.one_mul] at hp
    have := Int.mul_nonneg (Int.le_of_lt (price_ge a)) hp
    unfold bid at hn; omega
  by_cases e : 3 ≤ Root.agreement r a.1
  · obtain ⟨n,hn'⟩ := powered h
    obtain ⟨s,hs'⟩ := Nat.exists_eq_add_of_le e
    have hw : bid r m u = 8*(price u * 2^s * n) := by
      rw [bid,hn',hs',Int.pow_add,show (2:Int)^3=8 by decide]
      ac_rfl
    omega
  omega

end Ternary.Gannet
