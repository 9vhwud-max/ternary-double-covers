import Ternary.SpanPayBlock

/-! Simultaneous payments at three distances. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d}

noncomputable def outlay (L : List (Box d)) (a b c : Window d → Nat) (x : Window d) :=
  wt L x * paths L (mask L) a x +
    census 1 1 (fun y => b y * weighted L y x) + census 1 1 (fun y => c y * winners L y x)

theorem joint235 (h : Double L) (w : Five L) (a b c : Window d → Nat)
    (cost : ∀ y, a y * sharing L y + b y * customers L y + c y * users L y ≤ 1080 * dark L y) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (fun x => 20*Junction.bill L x - outlay L a b c x) := by
  have z : census 1 1 (outlay L a b c) ≤ 1080 * census 1 1 (dark L) := by
    have q := census_mono 1 1 cost
    rw [census_add,census_add,census_mul] at q
    unfold outlay
    rw [census_add,census_add,reverse_paths,
      flip_sum (fun x y => b y * weighted L y x),flip_sum (fun x y => c y * winners L y x)]
    simp only [census_mul]
    exact q
  have p (x) : 20*Junction.bill L x ≤
      (20*Junction.bill L x - outlay L a b c x) + outlay L a b c x := by omega
  have j := census_mono 1 1 p
  rw [census_mul,census_add] at j
  have := reserve h w
  omega

noncomputable def tariff235 (L : List (Box d)) (a b c : Nat) (x : Window d) :=
  20*Junction.bill L x - (a * (wt L x * routes L (mask L) x) +
    b * boosted L x + c * distance L x)

theorem fixed235 (h : Double L) (w : Five L) (a b c : Nat)
    (cost : ∀ y, 4 ≤ count L y → a * sharing L y + b * customers L y + c * users L y ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff235 L a b c) := by
  let f (m : Nat) (x : Window d) := m * dark L x
  have p (y) : f a y * sharing L y + f b y * customers L y + f c y * users L y ≤
      1080 * dark L y := by
    by_cases m : 4 ≤ count L y
    · simpa [f,dark,m] using cost y m
    simp [f,dark,m]
  have t := joint235 h w (f a) (f b) (f c) p
  have lin (i : Fin d) (x) (g : Window d → Nat) :
      allAt i (fun t => a * g t) x = a * allAt i g x := by
    simp only [allAt,sum4,sum3,Nat.mul_add]
  have sc (x) : scan (mask L) (f a) x = a * scan (mask L) (dark L) x := by
    unfold f
    simp only [scan,row,Nat.mul_left_comm _ a,lin,sumI_mul]
  have e (x) : paths L (mask L) (f a) x = a*routes L (mask L) x := by
    unfold routes paths
    rw [←sumI_mul];apply congrArg sumI;funext i
    by_cases v : Gold L i x <;> simp only [v,ite_true,ite_false,sc,Nat.mul_left_comm _ a,
      lin,Nat.mul_zero]
  have eq (x) : 20*Junction.bill L x - outlay L (f a) (f b) (f c) x = tariff235 L a b c x := by
    unfold outlay
    rw [e,Nat.mul_left_comm (wt L x)]
    simp only [f,Nat.mul_assoc b,Nat.mul_assoc c,census_mul];rfl
  simp only [eq] at t;exact t

theorem table235 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    {a b c : Nat} (cost : 120*a + 20*b + 12*c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff235 L a b c) := by
  apply fixed235 h w;intro y m
  have q := Nat.mul_le_mul_right a (sharing_cap h w cap m)
  have u := Nat.mul_le_mul_right c (show users L y ≤ 12 from far_bound h w cap y)
  have v := Nat.mul_le_mul_right b (show customers L y ≤ 20 by have := by_blocks h w y;omega)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm c];omega

theorem clears235 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    {a b c : Nat} (cost : 120*a + 20*b + 12*c ≤ 1080)
    (cheap : census 1 1 (tariff235 L a b c) ≤ 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := table235 h w cap cost
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem pure3 (L : List (Box d)) (x : Window d) :
    (3 ≤ boosted L x → tariff235 L 0 54 0 x ≤ 318) ∧
    (8 ≤ boosted L x → tariff235 L 0 54 0 x ≤ 48) ∧
    (9 ≤ boosted L x → tariff235 L 0 54 0 x = 0) := by
  have := max_bill L x
  unfold tariff235;omega


theorem all235 (h : Double L) (w : Five L) {a b c : Nat}
    (cost : 24 * sumI (mask L) * a + 20 * (sumI (mask L) / 5) * b +
      12 * (sumI (mask L) / 5) * c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff235 L a b c) := by
  apply fixed235 h w;intro y m
  have r : sharing L y ≤ 24 * sumI (mask L) := by
    unfold sharing scan; rw [←sumI_mul];apply sumI_mono;intro i
    rw [Nat.mul_comm 24]; exact Nat.mul_le_mul_left _ (row_cap h w m i)
  have q := Nat.mul_le_mul_right a r
  have u := Nat.mul_le_mul_right c (show users L y ≤ _ from far_any h w y)
  have v := Nat.mul_le_mul_right b (by_blocks h w y)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm c];omega

theorem use235 (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) :
    tariff235 L 1 30 30 x ≤
      480 - (8*D.length + 30*(boosted L x + distance L x)) := by
  have := count_routes h w (by omega : 18 < Junction.bill L x) nd z
  have := max_bill L x
  unfold tariff235 wt;rw [ite_eq_left e];omega

noncomputable def rebate235 (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x then min 16 (boosted L x + distance L x) else 0

theorem nine235 {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    12289 + 8*census 1 1 (Junction.high R) + census 1 1 (rebate235 R) ≤
      12*census 1 1 (Junction.charged R) + 2*census 1 1 (Junction.large R) +
      2*census 1 1 (peak R) := by
  have p (x : Window 9) : tariff235 R 1 30 30 x + 30*rebate235 R x ≤
      360*Junction.charged R x + 60*Junction.large R x + 60*peak R x := by
    have t := max_bill R x
    unfold tariff235 rebate235 Junction.charged Junction.large peak
    (repeat' split) <;> omega
  have a := census_mono 1 1 p
  simp only [census_add,census_mul] at a
  have := table235 h w (mask_cap w (by decide)) (a:=1) (b:=30) (c:=30) (by decide)
  have := compulsory h
  omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
