import Ternary.GannetSum

/-! A clear direction controls the entire regular mass. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def money (r : Point d) (m : Word Bool d) (a : Item d) :=
  if Root.agreement r a.1=0 then (bid r m a).toNat else 0

theorem payment (hc : Clear L r m i) {p q : Fin 3}
    (hp : p≠axis r i) (hq : q≠axis r i) (hpq : p≠q)
    (a : Item d) (ha : a∈L) :
    (money r m a : Int) ≤ offer r m i p a + offer r m i q a := by
  unfold money
  split
  · next h =>
    rw [Int.toNat_of_nonneg (clean_bid h m),bid_here r m i,offer,offer,←Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left (cheap _ _ _ _ _ hp hq hpq (clean_iff.mp h i))
      (stub_nonneg hc ha (clean_iff.mp h i))
  · exact Int.add_nonneg (offer_nonneg hc hp a ha) (offer_nonneg hc hq a ha)

theorem cap (h : Covers L) (hc : Clear L r m i) :
    total L (money r m) ≤ 4 := by
  obtain ⟨p,q,hp,hq,hpq⟩ := alt (axis r i)
  have ht := zsum_le (f:=fun a => (money r m a : Int))
    (g:=fun a => offer r m i p a+offer r m i q a) (payment hc hp hq hpq)
  rw [zsum_cast,zsum_plus,bond h,bond h] at ht
  omega

theorem forced (h : Covers L) (hc : Clear L r m i)
    (ha : a∈L) (hh : 2 < money r m a) :
    axis m i=true ∧ axis a.1 i=.omitOne (axis r i) := by
  have hz : Root.agreement r a.1=0 := by
    unfold money at hh; split at hh <;> omega
  have hn : axis a.1 i ≠ .one (axis r i) := clean_iff.mp hz i
  obtain ⟨p,hp,ht⟩ := other_hit _ _ hn
  have hv := zsum_member (offer_nonneg hc hp) ha
  rw [bond h,offer,ht,Int.natCast_one,Int.mul_one] at hv
  have hs := stub_nonneg hc ha hn
  rw [money,ite_eq_left hz,bid_here r m i] at hh
  apply (simple_sides _ _ _).2
  apply Int.lt_of_not_ge
  intro he
  have hw := Int.mul_le_mul_of_nonneg_left he hs
  rw [Int.mul_one] at hw
  omega

end Ternary.Gannet
