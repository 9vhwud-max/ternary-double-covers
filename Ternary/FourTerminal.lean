import Ternary.FourTariff
import Ternary.IslandPrice
import Ternary.OuterFive

/-! A joint tariff with exterior competition. The width-five version
retains both the receipts and the losses from productive lines. -/
namespace Ternary.Active.Refine.Cascade.Four
open Lower Chart
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}
  {M : Fin d → Window d → Nat}

theorem tariff_balance (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (five : size A = 5) (p : Pick L A M) :
    10*2489616*4^d + 3072*subtotal (fun x => w (h A x)) (Outer.bonus L A) ≤
    10*2580480*(2^d*L.length) + 3072*subtotal (fun x => w (h A x)) (Outer.tax L A) := by
  have r := pooled (t:=Foot.degree M) cov five p.run.off
    (fun a z => bound_size cov five p a z) (second cov p five)
  have b := Outer.balance cov hw (fun x => w (h A x))
    (fun i x z u => congrArg w (h_outside z.1.1 x u))
  have tr := transfer cov p w
  change _ = 3*subtotal (fun x => w (h A x) * Y L A x) (emptyAt L) at tr
  have v : census 1 1 (fun x => w (h A x)) =
      subtotal (fun x => w (h A x)) (active L A) +
      subtotal (fun x => w (h A x) * Y L A x) (occupied L) +
      subtotal (fun x => w (h A x) * Y L A x) (emptyAt L) := by
    unfold subtotal
    rw [←census_add,←census_add]
    apply congrArg (census 1 1)
    funext x
    have u : occupied L x + emptyAt L x = 1 := by unfold occupied emptyAt; split <;> decide
    rw [Nat.add_assoc,←Nat.mul_add,u,Nat.mul_one,←Nat.mul_add,outside_odd,Nat.mul_one]
  unfold expense at r
  rw [census_add,census_add,census_mul,census_mul,census_mul,tr,
    Nat.mul_right_comm (2^d) 2520 L.length] at r
  change 18*subtotal (fun x => w (h A x)*active L A x) (count L) +
    18*subtotal (fun x => w (h A x)*Y L A x) (occupied L) +
    6*(3*subtotal (fun x => w (h A x)*Y L A x) (emptyAt L)) ≤ _ at r
  have a := all_words A w
  rw [five] at a
  have e : 18 * (4^5 * census 1 1 (fun x => w (h A x))) = 2489616 * 4^d := by
    rw [a,Nat.mul_left_comm,value,Nat.mul_comm]
  omega

theorem covered (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (five : size A = 5) (p : Pick L A M)
    (pay : 908640*4^d + 3072*subtotal (fun x => w (h A x)) (Outer.tax L A) ≤
      3072*subtotal (fun x => w (h A x)) (Outer.bonus L A)) :
    2^d ≤ L.length := by
  have := tariff_balance cov hw five p
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem sink_four (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    17289 * 2^d ≤ 17920 * L.length := by
  obtain ⟨M,p⟩ := pick_guard (B:=fun _ => 0) (sink_guard cov tied sink)
  have t := tariff_balance cov (fun i a => Nat.le_trans (hw i a) (by decide)) five p
  have z : subtotal (fun x => w (h A x)) (Outer.tax L A) = 0 := by
    simp [subtotal,Outer.tax_free cov hw,census_const]
  rw [z] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

end Ternary.Active.Refine.Cascade.Four
