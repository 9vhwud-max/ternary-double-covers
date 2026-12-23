import Ternary.QuartzLift

/-! Only two small parameters, the number of ordinary singletons
and the minimum omitted-letter class, require finite comparisons. -/
namespace Ternary.Quartz
open Lower Chart Peak
set_option maxHeartbeats 4000000

def least (f b : Nat) :=
  if b=0 then (if 8<f then 1 else 0)
  else if b≥5 ∨ 40<f+4*b+16 then 3
  else if 40<f+2*b+32 then 2
  else 1

theorem feeBound (s f b : Nat) (m : Fin 3 → Nat)
    (size : s ≤ 20) (pos : 3 ≤ f) (cap : f ≤ s)
    (p : f+sum3 m=2*s) (y : ∀ j, 2*b ≤ m j ∧ m j+b ≤ s) :
    least f b ≤ fees 15 m := by
  have := y 0;have := y 1;have := y 2
  unfold sum3 at p
  have h (n) : levy 15 n=0 ∧ (n=0 ∨ 16 ≤ n) ∨ levy 15 n=1 := by
    unfold levy;split <;> omega
  have := h (m 0);have := h (m 1);have := h (m 2)
  simp only [fees,sum3]
  by_cases q : b=0
  · rw [least,ite_eq_left q]
    unfold extraFace;split <;> split <;> omega
  rw [least,ite_eq_right q];split <;> try omega
  split <;> omega

private theorem finite (f b : Nat) (lo : 3 ≤ f) (hi : f < 18) (cap : 3*b+f ≤ 20) :
    let w := f+2+least f b
    rate 0 f + 12*b < 12*w ∨ rate 1 f + 24*b < 24*w ∨ rate 2 f + 48*b < 48*w :=
  (by decide +kernel : ∀ i : Fin 18, ∀ j : Fin 6, 3 ≤ i.val → 3*j.val+i.val ≤ 20 →
    let w := i.val+2+least i.val j.val
    rate 0 i.val+12*j.val < 12*w ∨ rate 1 i.val+24*j.val < 24*w ∨
      rate 2 i.val+48*j.val < 48*w) ⟨f,hi⟩ ⟨b,by omega⟩ lo cap

theorem screen (s f b : Nat) (m : Fin 3 → Nat)
    (size : s ≤ 20) (pos : 3 ≤ f) (cap : 3*b+f ≤ s)
    (p : f+sum3 m=2*s) (y : ∀ j, 2*b ≤ m j ∧ m j+b ≤ s)
    (pay : ∀ k : Nat, 6*2^(k+1)*(f+2*1+fees 15 m) ≤ rate k f+6*2^(k+1)*b) :
    18 ≤ f ∧ 1 ≤ fees 15 m := by
  have w := feeBound s f b m size pos (by omega) p y
  have t : 18 ≤ f := by
    apply Nat.le_of_not_gt;intro nz
    have v := finite f b pos nz (by omega)
    have a := pay 0;have r := pay 1;have u := pay 2
    change 12*_ ≤ _ + 12*b at a
    change 24*_ ≤ _ + 24*b at r
    change 48*_ ≤ _ + 48*b at u
    dsimp only at v
    omega
  rw [least,ite_eq_left (show b=0 by omega),ite_eq_left (by omega)] at w
  exact ⟨t,w⟩

end Ternary.Quartz
