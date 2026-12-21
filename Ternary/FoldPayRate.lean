import Ternary.FoldPayUnion

/-! The fold rate preserves the full eight-corner discount. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


theorem all_union (h : Double L) (w : Five L) {a b v c : Nat}
    (cost : ∀ g f : Nat, g ≤ 20*(sumI (mask L)/5) → f ≤ 8*(sumI (mask L)/5) →
      2*g+7*f ≤ 64*(sumI (mask L)/5) →
      24*sumI (mask L)*a + 20*(sumI (mask L)/5)*b + g*v + f*c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L a b v c) := by
  apply fixed2345 h w;intro y m
  have r : sharing L y ≤ 24 * sumI (mask L) := by
    unfold sharing scan; rw [←sumI_mul];apply sumI_mono;intro i
    rw [Nat.mul_comm 24]; exact Nat.mul_le_mul_left _ (row_cap h w m i)
  have q := Nat.mul_le_mul_right a r
  have u := cost _ _ (cap_four h w y) (cap_five h w y) (union_all h w y)
  have t := Nat.mul_le_mul_right b (by_blocks h w y)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm v,Nat.mul_comm c];omega

theorem table45 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    {a b v c : Nat} (cost : ∀ g f : Nat, g ≤ 20 → f ≤ 8 → 2*g+7*f ≤ 64 →
      120*a + 20*b + g*v + f*c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L a b v c) := by
  apply fixed2345 h w;intro y m
  have q := Nat.mul_le_mul_right a (sharing_cap h w cap m)
  have u : buyers5 L y ≤ 8 := by have := cap_five h w y;omega
  have r : buyers4 L y ≤ 20 := by have := cap_four h w y;omega
  have t := Nat.mul_le_mul_right b (show customers L y ≤ 20 by have := by_blocks h w y;omega)
  have := cost _ _ r u (union45 h w cap y)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm v,Nat.mul_comm c];omega

theorem fold_rates (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L 1 30 12 36) := by
  apply table45 h w cap
  intro g f;omega

theorem fold_strict (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (cheap : census 1 1 (tariff2345 L 1 30 12 36) ≤ 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := fold_rates h w cap
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem fold_use (h : HubBox.Peak L x b c)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) :
    tariff2345 L 1 30 12 36 x ≤
      480 - (8*D.length + 30*boosted L x + 12*fours L x + 36*distance L x) := by
  rw [←far_equal h]
  have e : 21 < Junction.bill L x := reg_high ⟨_,_,h⟩
  have := count_routes h.cov h.cap (by omega : 18 < Junction.bill L x) nd z
  have := max_bill L x
  unfold tariff2345 wt;rw [ite_eq_left e];omega

theorem fold_le (h : HubBox.Peak L x b c) :
    tariff2345 L 1 30 12 36 x =
      tariff235 L 1 30 30 x - (12*fours L x + 6*distance L x) := by
  unfold tariff2345 tariff235
  rw [far_equal h];omega

theorem fold_split (h : HubBox.Peak L x b c) {f : Fin 5 → Fin d}
    (w : Wheel L x b f) (p : Rim.Claim L x b c f 8) :
    tariff2345 L 1 30 12 36 x = 0 := by
  rw [fold_le h,(one_split h w p).2.1];omega

theorem fold_far (h : HubBox.Peak L x b c) :
    (4 ≤ distance L x → tariff2345 L 1 30 12 36 x ≤ 336) ∧
    (14 ≤ distance L x → tariff2345 L 1 30 12 36 x = 0) ∧
    (4 ≤ distance L x → tariff2345 L 0 0 0 135 x = 0) := by
  have := max_bill L x
  unfold tariff2345
  rw [far_equal h];omega

noncomputable def payback (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x then
    min 480 (4*routes L (mask L) x + 30*boosted L x + 12*fours L x + 36*fives L x) else 0

theorem fold_nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    368640 + 16*census 1 1 (single R) + 560*census 1 1 (free R) +
      420*census 1 1 (residue R) + 240*census 1 1 (Junction.high R) +
      20*census 1 1 (Junction.spare R) + census 1 1 (payback R) ≤
      360*census 1 1 (Junction.charged R) + 60*census 1 1 (Junction.large R) +
      60*census 1 1 (peak R) := by
  have p (x : Window 9) : tariff2345 R 1 30 12 36 x + payback R x ≤
      360*Junction.charged R x + 60*Junction.large R x + 60*peak R x := by
    have t := max_bill R x
    unfold tariff2345 payback Junction.charged Junction.large peak wt
    (repeat' split) <;> omega
  have a := census_mono 1 1 p
  simp only [census_add,census_mul] at a
  have := fold_rates h w (mask_cap w (by decide))
  omega


end Ternary.Active.Refine.Foot.Offset.Front.Purse
