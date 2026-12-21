import Ternary.SpanPayJoin
import Ternary.SpanSplitPay

/-! From actual completing occurrences to the three-distance tariff. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d}
  {b c : Box d} {f : Fin 5 → Fin d}

/-- A single fully paired split erases the whole charge.
No assumption on how many other cycles split. -/
theorem one_split (h : HubBox.Peak L x b c) (w : Wheel L x b f)
    (p : Rim.Claim L x b c f 8) :
    16 ≤ boosted L x ∧ tariff235 L 1 30 30 x = 0 ∧ rebate235 L x = 16 := by
  obtain ⟨D,nd,l,info⟩ := Rim.extract h w p
  have e : 21 < Junction.bill L x := by
    rw [(extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1];decide
  have t := full8 h.cov h.cap e nd l info
  have := max_bill L x
  unfold tariff235 rebate235;rw [ite_eq_left e];omega

theorem wheel_rate (h : HubBox.Peak L x b c) (w : Wheel L x b f)
    {P : Fin 5 → Nat} (pay : ∀ r, Rim.Claim L x b c (rot f r) (P r))
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) :
    tariff235 L 1 30 30 x ≤ 480 - (8*D.length + 30*(sumI P + distance L x)) := by
  have e : 21 < Junction.bill L x := by
    rw [(extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1];decide
  have := use235 h.cov h.cap e nd z
  have := Rim.sumPaid h w pay
  have := base_boost L x
  omega

theorem many_splits (h : HubBox.Peak L x b c) (w : Wheel L x b f)
    {P : Fin 5 → Nat} (pay : ∀ r, Rim.Claim L x b c (rot f r) (P r)) :
    (4 ≤ sumI P + distance L x → tariff235 L 1 30 30 x ≤ 360) ∧
    (16 ≤ sumI P + distance L x → tariff235 L 1 30 30 x = 0) ∧
    (9 ≤ sumI P → tariff235 L 0 54 0 x = 0) := by
  have := max_bill L x
  have := Rim.sumPaid h w pay
  have := base_boost L x
  unfold tariff235;omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
