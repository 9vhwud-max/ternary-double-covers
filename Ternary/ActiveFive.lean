import Ternary.ActiveFiveStep

/-! Uniform lower bounds in terms of the number of active projections. -/
namespace Ternary.Active
open Chart
variable {d : Nat} {L : List (Box d)}

theorem active_lift {r m : Nat} (price : ∀ l : List (Box r), Modular l → m ≤ l.length)
    (h : Double L) (mask : Word Bool d) (size : marked mask ≤ r) (hd : r ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    m * 2^(d-r) ≤ L.length := by
  apply mask_lift price mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem four_marked (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 4) (hd : 4 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    21 * 2^(d-4) ≤ L.length :=
  active_lift (fun _ => Modular.four) h mask size hd off

theorem five_marked (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 5) (hd : 5 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    39 * 2^(d-5) ≤ L.length :=
  active_lift (fun _ => Modular.five) h mask size hd off

theorem six_marked (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 6) (hd : 6 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    72 * 2^(d-6) ≤ L.length :=
  active_lift (fun _ => Modular.six) h mask size hd off

theorem seven_marked (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 7) (hd : 7 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    133 * 2^(d-7) ≤ L.length :=
  active_lift (fun _ => Modular.seven) h mask size hd off

theorem eight_marked (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8) (hd : 8 ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    247 * 2^(d-8) ≤ L.length :=
  active_lift (fun _ => Modular.eight) h mask size hd off

/-- A putative exception in any dimension has at least eight active projections. -/
theorem seven_active_strict (h : Double L) (mask : Word Bool d) (size : marked mask ≤ 7)
    (off : ∀ i, axis mask i = false → inactive L i) : 2^d < L.length := by
  by_cases hd : 7 ≤ d
  · have := seven_marked h mask size hd off
    have : 2^d = 128*2^(d-7) := by
      rw [show 128 = 2^7 by rfl,←Nat.pow_add,Nat.add_sub_of_le hd]
    have hp := Nat.two_pow_pos (d-7)
    omega
  by_cases hz : d=0
  · subst d
    have eq : (fun b : Box 0 => hit b ()) = (fun _ => 1) := rfl
    have ht : Lower.total L (fun b => hit b ()) = 2 := h ()
    rw [eq,total_const] at ht
    simp at ht ⊢; omega
  exact through_seven (by omega) (by omega) h

end Ternary.Active
