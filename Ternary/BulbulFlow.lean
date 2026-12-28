import Ternary.BulbulStar

/-! Mark counts propagate twice through the four cuts. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem hit_pass (B : List (Box (d+1))) (u : Cut) (w : Window d) :
    2*hits B (u,w) ≤ Greylag.four (fun x => hits (crop x B) w) := by
  induction B with
  | nil => exact Nat.le_refl 0
  | cons b B ih =>
    have add (x : Cut) : hits (crop x (b::B)) w =
        shows x b.1*mark w b.2 + hits (crop x B) w := by
      by_cases e : shows x b.1=1
      · simp only [crop,e,ite_true,hits,total_cons,Nat.one_mul]
      have z : shows x b.1=0 := by unfold shows at e ⊢; omega
      simp [crop,z,hits]
    have eq : Greylag.four (fun x => shows x b.1*mark w b.2) = 2*mark w b.2 := by
      rw [←Greylag.faces b.1]
      simp only [Greylag.four,Nat.add_mul]
    have y : shows u b.1 ≤ 1 := by unfold shows; omega
    have r := Nat.mul_le_mul_right (mark w b.2) y
    rw [hits_crop] at ih ⊢
    simp only [add,four_add,eq]
    omega

def price (L : List (Box d)) (k : Nat) (w : Window d) := k*(hits L w/2)

theorem price_pass (e : Even B) (k : Nat) (u : Cut) (w : Window d) :
    2*price B k (u,w) ≤ Greylag.four (fun x => price (crop x B) k w) := by
  have t (x : Cut) := hits_even (even_crop e x) w
  have t0 := t (some 0)
  have t1 := t (some 1)
  have t2 := t (some 2)
  have ts := t none
  have y := hit_pass B u w
  have s : 2*(hits B (u,w)/2) ≤ Greylag.four (fun x => hits (crop x B) w/2) := by
    simp only [Greylag.four] at y ⊢
    omega
  simpa only [Greylag.four,price,Nat.mul_add,Nat.mul_left_comm k 2] using
    Nat.mul_le_mul_left k s

open scoped Classical in
noncomputable def slack (L : List (Box d)) (a : Nat) :=
  if Full L then 0 else a

theorem small (L : List (Box d)) (a : Nat) : slack L a ≤ a := by
  unfold slack;split <;> omega

theorem free_full (h : Full L) (a : Nat) : slack L a=0 :=
  ite_eq_left h

end Ternary.Bulbul
