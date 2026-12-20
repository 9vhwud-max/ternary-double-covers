import Ternary.BasinBin

/-! Small integer certificate. Price a box on its entire hit set, not
separately on the parts of that set lying in different islands. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower SupportCode
variable {d : Nat}

def w : Nat → Nat
  | 0 => 267 | 1 => 173 | 2 => 278 | 3 => 325 | 4 => 276 | _ => 0

def g : Nat → Nat
  | 0 => 52 | 1 => 52 | 2 => 122 | _ => 0

def Q : Nat → Nat → Nat
  | _, 0 => 4272
  | 1, 1 => 4269
  | 2, 1 => 4059
  | 3, 1 => 3537
  | _, 1 => 2768
  | 2, 2 => 4696
  | 3, 2 => 4696
  | _, 2 => 4448
  | _, 3 => 5200
  | _, 4 => 4416
  | _, _ => 0

set_option maxHeartbeats 2000000 in
theorem tariff : ∀ i j t : Fin 6, j.val ≤ i.val → t.val + i.val ≤ 5 →
    16*w j.val ≤ Q i.val j.val ∧
    9*w j.val + 3*w (j.val+1)*t.val + g j.val*(11-2*j.val)*t.val ≤
      Q i.val j.val + 3*g j.val*(t.val*t.val) := by decide +kernel

theorem ceiling : ∀ i : Fin 6, expand 1 i.val (Q i.val) ≤ 2^i.val * 4272 := by decide +kernel

theorem value : 18 * expand 3 5 w = 4381128 := by decide

noncomputable def charge (A : Fin d → Prop) (x : Window d) (b : Box d) :=
  oddHit x b * Q (k A b) (h A x)

theorem box_cap (A : Fin d → Prop) (five : size A = 5) (b : Box d) :
    census 1 1 (fun x => charge A x b) ≤ 2^d * 4272 := by
  have low : k A b ≤ size A := by
    apply Chart.sumI_mono
    intro i; split <;> omega
  have c : expand 1 (k A b) (Q (k A b)) ≤ 2^(k A b) * 4272 :=
    ceiling ⟨k A b,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k A b))
  unfold charge
  rw [on_box,Nat.mul_left_comm _ (2^d)]
  exact Nat.mul_le_mul_left _ c

theorem budget (A : Fin d → Prop) (five : size A = 5) (L : List (Box d)) :
    census 1 1 (fun x => total L (charge A x)) ≤ 2^d * 4272 * L.length := by
  rw [census_total]
  exact Nat.le_trans (total_le L _ (fun _ => 2^d * 4272) (fun b _ => box_cap A five b))
    (Nat.le_of_eq (total_const _ _))

end Ternary.Active.Refine.Cascade
