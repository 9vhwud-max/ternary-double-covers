import Ternary.NightjarTransfer

/-! Hamming-weighted charge with an integer quadratic envelope. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def ramp (l : Nat) := 2*l+5

theorem two_squares (a b : Nat) : 2*(a*b) ≤ a*a + b*b := by
  have h (x y : Nat) (e : x ≤ y) : 2*(x*y) ≤ x*x + y*y := by
    have t := Nat.mul_le_mul_right (y-x) e
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at t
    have u := Nat.mul_le_mul_left x e
    have v := Nat.mul_le_mul_right y e
    omega
  rcases Nat.le_total a b with t|t
  · exact h a b t
  · rw [Nat.mul_comm a b,Nat.add_comm];exact h b a t

theorem ramp_cap (d l : Nat) (h : l ≤ d) :
    3*ramp l + 2*ramp (l+1)*(d-l) ≤ d*d+10*d+19 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have a := two_squares (l+2) s
  simp only [ramp,Nat.mul_add,Nat.add_mul,Nat.mul_comm s l, Nat.mul_assoc] at a ⊢
  omega

theorem bare_cap (d l : Nat) (h : l ≤ d) :
    4*(l+(l+1)*(d-l)) ≤ d*d+4*d := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have a := two_squares l s
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm s l,Nat.one_mul]
  omega

theorem high_charge (f : Word Bool d → Nat) :
    3*maskSum d (fun m => ramp (pop m)*f m) +
    2*maskSum d (fun m => ramp (pop m)*toll f m) ≤
      (d*d+10*d+19)*maskSum d f := by
  rw [shift,← grow,← grow,← mask_add,← grow]
  apply mask_mono
  intro m
  have k := ramp_cap d (pop m) (by have := missing m;omega)
  calc
    _ = (3*ramp (pop m)+2*ramp (pop m+1)*(d-pop m))*f m := by
      rw [Nat.add_mul]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ k

theorem bare_charge (f : Word Bool d → Nat) :
    4*(maskSum d (fun m => pop m*f m) + maskSum d (fun m => pop m*toll f m)) ≤
      (d*d+4*d)*maskSum d f := by
  rw [shift (fun j => j),← mask_add,← grow,← grow]
  apply mask_mono
  intro m
  have k := bare_cap d (pop m) (by have := missing m;omega)
  calc
    _ = 4*(pop m+(pop m+1)*(d-pop m))*f m := by
      rw [Nat.mul_assoc 4 (pop m + (pop m+1)*(d-pop m)) (f m),
        Nat.add_mul (pop m) ((pop m+1)*(d-pop m)) (f m)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ k

theorem ramp_sum (d : Nat) :
    maskSum d (fun m => ramp (pop m)) = (d+5)*2^d := by
  unfold ramp
  rw [mask_add,grow,flat,mass_pop,Nat.add_mul]

end Ternary.Nightjar
