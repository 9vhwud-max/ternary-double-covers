import Ternary.FoldPayBlock

/-! Simultaneous payments at four distances. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d}

noncomputable def outgo (L : List (Box d)) (a b v c : Window d → Nat) (x : Window d) :=
  wt L x * paths L (mask L) a x +
    census 1 1 (fun y => b y * weighted L y x) + census 1 1 (fun y => v y * fourth L y x) +
    census 1 1 (fun y => c y * fifth L y x)

theorem joint2345 (h : Double L) (w : Five L) (a b v c : Window d → Nat)
    (cost : ∀ y, a y * sharing L y + b y * customers L y + v y * buyers4 L y + c y * buyers5 L y ≤ 1080 * dark L y) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (fun x => 20*Junction.bill L x - outgo L a b v c x) := by
  have z : census 1 1 (outgo L a b v c) ≤ 1080 * census 1 1 (dark L) := by
    have q := census_mono 1 1 cost
    rw [census_add,census_add,census_add,census_mul] at q
    unfold outgo
    rw [census_add,census_add,census_add,reverse_paths,
      flip_sum (fun x y => b y * weighted L y x),flip_sum (fun x y => v y * fourth L y x),
      flip_sum (fun x y => c y * fifth L y x)]
    simp only [census_mul]
    exact q
  have p (x) : 20*Junction.bill L x ≤
      (20*Junction.bill L x - outgo L a b v c x) + outgo L a b v c x := by omega
  have j := census_mono 1 1 p
  rw [census_mul,census_add] at j
  have := reserve h w
  omega

noncomputable def tariff2345 (L : List (Box d)) (a b v c : Nat) (x : Window d) :=
  20*Junction.bill L x - (a * (wt L x * routes L (mask L) x) +
    b * boosted L x + v * fours L x + c * fives L x)

theorem fixed2345 (h : Double L) (w : Five L) (a b v c : Nat)
    (cost : ∀ y, 4 ≤ count L y → a * sharing L y + b * customers L y + v * buyers4 L y + c * buyers5 L y ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L a b v c) := by
  let f (m : Nat) (x : Window d) := m * dark L x
  have p (y) : f a y * sharing L y + f b y * customers L y + f v y * buyers4 L y + f c y * buyers5 L y ≤
      1080 * dark L y := by
    by_cases m : 4 ≤ count L y
    · simpa [f,dark,m] using cost y m
    simp [f,dark,m]
  have t := joint2345 h w (f a) (f b) (f v) (f c) p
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
  have eq (x) : 20*Junction.bill L x - outgo L (f a) (f b) (f v) (f c) x = tariff2345 L a b v c x := by
    unfold outgo
    rw [e,Nat.mul_left_comm (wt L x)]
    simp only [f,Nat.mul_assoc b,Nat.mul_assoc v,Nat.mul_assoc c,census_mul];rfl
  simp only [eq] at t;exact t

theorem table2345 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    {a b v c : Nat} (cost : 120*a + 20*b + 20*v + 8*c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L a b v c) := by
  apply fixed2345 h w;intro y m
  have q := Nat.mul_le_mul_right a (sharing_cap h w cap m)
  have u := Nat.mul_le_mul_right c (show buyers5 L y ≤ 8 by have := cap_five h w y;omega)
  have r := Nat.mul_le_mul_right v (show buyers4 L y ≤ 20 by have := cap_four h w y;omega)
  have t := Nat.mul_le_mul_right b (show customers L y ≤ 20 by have := by_blocks h w y;omega)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm v,Nat.mul_comm c];omega

theorem clears2345 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    {a b v c : Nat} (cost : 120*a + 20*b + 20*v + 8*c ≤ 1080)
    (cheap : census 1 1 (tariff2345 L a b v c) ≤ 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := table2345 h w cap cost
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem all2345 (h : Double L) (w : Five L) {a b v c : Nat}
    (cost : 24 * sumI (mask L) * a + 20 * (sumI (mask L) / 5) * b +
      20 * (sumI (mask L) / 5) * v + 8 * (sumI (mask L) / 5) * c ≤ 1080) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (tariff2345 L a b v c) := by
  apply fixed2345 h w;intro y m
  have r : sharing L y ≤ 24 * sumI (mask L) := by
    unfold sharing scan; rw [←sumI_mul];apply sumI_mono;intro i
    rw [Nat.mul_comm 24]; exact Nat.mul_le_mul_left _ (row_cap h w m i)
  have q := Nat.mul_le_mul_right a r
  have u := Nat.mul_le_mul_right c (cap_five h w y)
  have f := Nat.mul_le_mul_right v (cap_four h w y)
  have t := Nat.mul_le_mul_right b (by_blocks h w y)
  rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_comm v,Nat.mul_comm c];omega

theorem use2345 {b c : Box d} (h : HubBox.Peak L x b c)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) :
    tariff2345 L 1 20 20 20 x ≤
      480 - (8*D.length + 20*(boosted L x + fours L x + distance L x)) := by
  rw [←far_equal h]
  have e : 21 < Junction.bill L x := reg_high ⟨_,_,h⟩
  have := count_routes h.cov h.cap (by omega : 18 < Junction.bill L x) nd z
  have := max_bill L x
  unfold tariff2345 wt;rw [ite_eq_left e];omega

noncomputable def rebate2345 (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x then min 24 (boosted L x + fours L x + fives L x) else 0

theorem nine2345 {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    18433 + 12*census 1 1 (Junction.high R) + census 1 1 (rebate2345 R) ≤
      18*census 1 1 (Junction.charged R) + 3*census 1 1 (Junction.large R) +
      3*census 1 1 (peak R) := by
  have p (x : Window 9) : tariff2345 R 1 20 20 20 x + 20*rebate2345 R x ≤
      360*Junction.charged R x + 60*Junction.large R x + 60*peak R x := by
    have t := max_bill R x
    unfold tariff2345 rebate2345 Junction.charged Junction.large peak
    (repeat' split) <;> omega
  have a := census_mono 1 1 p
  simp only [census_add,census_mul] at a
  have := table2345 h w (mask_cap w (by decide)) (a:=1) (b:=20) (v:=20) (c:=20) (by decide)
  have := compulsory h
  omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
