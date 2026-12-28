import Ternary.StonechatCash

/-! Bind both plane tickets and the six line payments to one panel budget. -/
namespace Ternary.Stonechat
open Lower Chart
set_option maxHeartbeats 2950000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
theorem bill_expansion (o k : Nat) (a : Band) :
    bill o k a=3*start o k+1200*sumRate a+slope o k*sumRate a := by
  simp only [bill,stub,fee,ticket,add3,mul3,sumRate]
  rw [Nat.add_mul]
  have y : tri (fun _ => start o k)=3*start o k := by simp only [tri];omega
  rw [y];omega

structure Account (q : Plate) (a b : Band) (k j : Nat) : Prop where
  valid : Rules q
  left : sumRate a + rate q ≤ 12
  right : sumRate b + rate q ≤ 12
  shares : k+j+sq (support q)=9

def Cap (z o p f k j : Nat) (a b : Band) (x y : Rays) :=
  bill o k a+bill p j b+pay x+pay y+600*z≤28800+due f x+due f y

theorem cap {q : Plate} {a b : Band} {k j o p f e : Nat}
    (r : Account q a b k j) (w : Lease o p f e) (m : e≤rate q) :
    Cap (q none none) o p f k j a b (scan q) (scan (turn q)) := by
  have p0 := pay_both r.valid
  have p1 := panel_price w (support q) (fun _ _ => lit_bound _) r.shares
  rw [←scan_due] at p1
  have u := r.left
  have v := r.right
  have t := Nat.mul_le_mul_left (slope o k) (show sumRate a ≤ 12-e by omega)
  have s := Nat.mul_le_mul_left (slope p j) (show sumRate b ≤ 12-e by omega)
  unfold Cap
  rw [bill_expansion,bill_expansion]
  unfold rent at p1
  rw [Nat.mul_add (12-e),Nat.mul_comm (12-e),Nat.mul_comm (12-e)] at p1
  omega

theorem plain {q : Plate} {a b : Band} {k j : Nat} (r : Account q a b k j)
    (z : 0<q none none) :
    Cap (q none none) 3 3 2 k j a b (scan q) (scan (turn q)) :=
  cap r uniform (one_rate r.valid z)

theorem plain_hot {q : Plate} {a b : Band} {k j : Nat} (r : Account q a b k j)
    (z : 2≤q none (some 0)) :
    Cap (q none none) 0 0 1 k j a b (scan q) (scan (turn q)) :=
  cap r hot_pair (one_rate r.valid (by omega : 0<q none (some 0)))

theorem plain_cold {q : Plate} {a b : Band} {k j : Nat} (r : Account q a b k j) :
    Cap (q none none) 2 1 0 k j a b (scan q) (scan (turn q)) :=
  cap r cold_pair (Nat.zero_le _)

end Ternary.Stonechat
