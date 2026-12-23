import Ternary.OakLift

/-! No total dimension cap for eight active axes. The unrestricted nine-dimensional question remains open. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    529 ≤ L.length + R.length := by
  have := repair_bound (fun _ => Larch.lower8) (fun _ => lower8m) h hr
  omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    18 ≤ R.length ∧ (L.length = 496 → 33 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 259 266 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => lower8m) (fun _ => Larch.lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem eight_axes {d : Nat} {L : List (Box d)} (h : Double L) (mask : Word Bool d)
    (size : marked mask ≤ 8) (hd : 8 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    259*2^(d-8) ≤ L.length :=
  active_lift (fun _ => lower8m) h mask size hd off

theorem strict {d : Nat} {L : List (Box d)} (h : Double L) (mask : Word Bool d)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    2^d < L.length := by
  by_cases hd : 8 ≤ d
  · have := eight_axes h mask size hd off
    have : 2^d = 256*2^(d-8) := by
      rw [show 256 = 2^8 by rfl,← Nat.pow_add,Nat.add_sub_of_le hd]
    have hp := Nat.two_pow_pos (d-8)
    omega
  by_cases hz : d=0
  · subst d
    have eq : (fun b : Box 0 => hit b ()) = (fun _ => 1) := rfl
    have ht : Lower.total L (fun b => hit b ()) = 2 := h ()
    rw [eq,total_const] at ht
    simp at ht ⊢; omega
  exact through_seven (by omega) (by omega) h

theorem nine_axes {d : Nat} {L : List (Box d)} (h : Double L) (mask : Word Bool d)
    (size : marked mask ≤ 9) (hd : 9 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    482*2^(d-9) ≤ L.length :=
  active_lift (fun _ => lower9m) h mask size hd off

end Ternary.Oak
