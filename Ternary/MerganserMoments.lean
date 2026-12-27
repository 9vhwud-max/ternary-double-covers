import Ternary.LoonDeletion

namespace Ternary.Merganser
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon

/-! Polynomial identities for two centered fourth moments. -/

section
def fourth (x y : Nat) := (x-y)^4+(y-x)^4

theorem polar (x y : Nat) :
    fourth x y + 4*x*y*(x^2+y^2) = x^4+y^4+6*x^2*y^2 := by
  unfold fourth
  rcases Nat.le_total x y with h|h <;>
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h <;>
    rw [ha] <;> simp <;> grind

def pos4 (x y n : Nat) :=
  x^4+y^4+6*x^2*y^2+18*n*(x^2+y^2)+24*n*y+27*n^2
def neg4 (x y n : Nat) :=
  4*x*y*(x^2+y^2)+36*n*x*y+24*n*x+6*n

theorem step4 (x y n : Nat) :
    pos4 (x+1) (y+4) n + 3*pos4 (x+1) y n + 4*neg4 x y (n+1) =
      neg4 (x+1) (y+4) n + 3*neg4 (x+1) y n + 4*pos4 x y (n+1) := by
  unfold pos4 neg4
  grind

def pos2 (x y n : Nat) :=
  x^4+y^4+6*x^2*y^2+6*n*(x^2+y^2)+3*n^2
def neg2 (x y n : Nat) :=
  4*x*y*(x^2+y^2)+12*n*x*y+2*n

theorem step2 (x y n : Nat) :
    pos2 (x+1) (y+2) n + pos2 (x+1) y n + 2*neg2 x y (n+1) =
      neg2 (x+1) (y+2) n + neg2 (x+1) y n + 2*pos2 x y (n+1) := by
  unfold pos2 neg2
  grind
end

/-! Fourth moments over all windows and over the marks of a fixed occurrence. -/

section
theorem four_layers (n t x y : Nat) :
    allWeight n (fun s => fourth (x+n) (y+4*s)) t + 4^n*neg4 x (y+4*t) n =
      4^n*pos4 x (y+4*t) n := by
  induction n generalizing x t with
  | zero => simpa [allWeight,neg4,pos4] using polar x (y+4*t)
  | succ n ih =>
    have hs := ih (t+1) (x+1)
    have h0 := ih t (x+1)
    have ht := congrArg (fun z => 4^n*z) (step4 x (y+4*t) n)
    rw [show y+4*t+4 = y+4*(t+1) by omega] at ht
    rw [allWeight,Nat.pow_succ,show x+(n+1)=x+1+n by omega]
    grind

theorem two_layers (n t x y : Nat) :
    costWeight n (fun s => fourth (x+n) (y+2*s)) t + 2^n*neg2 x (y+2*t) n =
      2^n*pos2 x (y+2*t) n := by
  induction n generalizing x t with
  | zero => simpa [costWeight,neg2,pos2] using polar x (y+2*t)
  | succ n ih =>
    have hs := ih (t+1) (x+1)
    have h0 := ih t (x+1)
    have ht := congrArg (fun z => 2^n*z) (step2 x (y+2*t) n)
    rw [show y+2*t+2 = y+2*(t+1) by omega] at ht
    rw [costWeight,Nat.pow_succ,show x+(n+1)=x+1+n by omega]
    grind

theorem all_fourth (d : Nat) :
    census 1 1 (d:=d) (fun v => fourth d (4*stars v)) + 4^d*(6*d) =
      4^d*(27*d^2) := by
  rw [layer_total (fun s => fourth d (4*s))]
  simpa [pos4,neg4] using four_layers d 0 0 0

theorem box_fourth (n : Nat) :
    costWeight n (fun s => fourth n (2*s)) 0 + 2^n*(2*n) = 2^n*(3*n^2) := by
  simpa [pos2,neg2] using two_layers n 0 0 0

def boxLoss (d k s : Nat) := fourth (d-k) (2*s)
def variation (L : List (Box d)) (v : Window d) :=
  total (units L v) (fun b => boxLoss d (pairs b) (stars v))

theorem per_box (b : Box d) :
    2^pairs b * costWeight (d-pairs b) (boxLoss d (pairs b)) 0 ≤
      3*d^2*2^d := by
  have hh := pairs_le b
  have he : 2^pairs b * 2^(d-pairs b) = 2^d := by rw [←Nat.pow_add,Nat.add_sub_of_le hh]
  have hw := Nat.mul_le_mul_left (2^pairs b)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (box_fourth (d-pairs b))))
  rw [←Nat.mul_assoc _ (2^(d-pairs b)),he] at hw
  have := Nat.mul_le_mul_left (2^d*3) (Nat.pow_le_pow_left (Nat.sub_le d (pairs b)) 2)
  unfold boxLoss
  grind

theorem variation_bound (L : List (Box d)) :
    census 1 1 (variation L) ≤ 3*d^2*2^d*L.length := by
  unfold variation
  rw [layer_units L (boxLoss d),←total_const L]
  exact total_le _ _ _ (fun b _ => per_box b)
end

end Ternary.Merganser
