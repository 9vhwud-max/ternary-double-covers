import Ternary.BulbulBudget

/-! Paying an arbitrary signed mark comparison. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem start {L R D : List (Box 0)} (g : Back L R D k a) :
    2^0+D.length+price L k () ≤ R.length+slack L a := by
  have c (L : List (Box 0)) : hits L ()=L.length := by
    change total L (fun _ => 1)=L.length
    rw [total_const,Nat.one_mul]
  obtain ⟨r,h,t⟩ := g ()
  rw [c,c,c] at r h t
  change 1+D.length+k*(hits L ()/2) ≤ R.length+slack L a
  rw [c]
  by_cases o : 0<L.length
  · have := h o; omega
  have z : L=[] := List.length_eq_zero_iff.mp (by omega)
  subst L
  have b : bit ([] : List (Box 0)) ()=0 := rfl
  have f : slack ([] : List (Box 0)) a=a := ite_eq_right (by simp [Full])
  by_cases j : a=0
  · have := t (.inl j); omega
  omega

/-- Signed domination, with a simultaneous price at an arbitrary window. -/
theorem account (e : Even L) (c : Clean L) (g : Back L R D k a) (l : a≤1)
    (w : Window d) :
    2^d + D.length + price L k w ≤ R.length + slack L a := by
  induction d generalizing a with
  | zero => exact start g
  | succ d ih =>
    obtain ⟨u,w⟩ := w
    obtain ⟨b,hb,t,r⟩ := select e g c l
    have p := four_mono
      (f:=fun v => 2^d+(crop v D).length+price (crop v L) k w)
      (g:=fun v => (crop v R).length+slack (crop v L) (b v))
      (fun v => ih (even_crop e v) (c.2 v) (t v) (hb v) w)
    have eq : Greylag.four (fun _ => 2^d) = 4*2^d := by
      simp only [Greylag.four];omega
    rw [four_add,four_add,four_add,eq,crop_len,crop_len] at p
    have f := price_pass e k u w
    rw [Nat.pow_succ]
    omega

theorem paid (e : Even L) (c : Clean L) (g : Back L R D k 0)
    (w : Window d) :
    2^d + D.length + k*(hits L w/2) ≤ R.length := by
  have p := account e c g (by decide) w
  have a := small L 0
  unfold price at p
  omega

end Ternary.Bulbul
