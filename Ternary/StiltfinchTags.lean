import Ternary.EuphoniaBound

/-! Three line filters on the mass of an extension. -/
namespace Ternary.Stiltfinch
open Lower Chart
set_option maxHeartbeats 6250000
set_option maxRecDepth 6256

open Auk Eider Blackcap Cassowary


/-- The displacement is encoded after adding twenty. -/
def tagLine (r m : Nat) : Nat :=
  if r=0 then
    if m=2 then 2 else if m=3 then 60 else if m=4 then 51 else
      if m=5 then 25 else 20
  else if r=2 then
    if m=2 then 35 else if m=3 then 0 else if m=4 then 16 else
      if m=6 then 22 else 20
  else if r=3 then
    if m=3 then 2 else if m=4 then 26 else if m=5 then 26 else
      if m=6 then 12 else 20
  else 20

def tariff (r : Nat) :=
  if r=0 then 226 else if r=2 then 192 else if r=3 then 128 else 0

def sqGap (a b : Nat) := (a-b)^2+(b-a)^2

def reserve (r m : Nat) := tariff r*sqGap (tagLine r m) 20

def spread (r m n : Nat) :=
  tariff r*sqGap (tagLine r m) (tagLine r n)

theorem sqGap_expand (a b : Nat) :
    sqGap a b+2*a*b=a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [sqGap, Nat.add_sub_cancel_left,
      Nat.sub_eq_zero_of_le (Nat.le_add_right a c)]
    grind
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [sqGap, Nat.add_sub_cancel_left,
      Nat.sub_eq_zero_of_le (Nat.le_add_right b c)]
    grind

theorem tag_cap (r m : Nat) : tagLine r m ≤ 60 := by
  unfold tagLine
  repeat' first | split | decide

theorem tag_outside (r m : Nat) (h : m=0 ∨ 6<m) : tagLine r m=20 := by
  unfold tagLine; split <;> simp [show m≠2 by omega,show m≠3 by omega,
    show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]

theorem reserve_cap (r m : Nat) : reserve r m ≤ 361600 := by
  have ht : tariff r≤226 := by unfold tariff; repeat' first | split | decide
  have he : ∀ x : Fin 61, sqGap x.val 20 ≤1600 := by decide +kernel
  exact Nat.mul_le_mul ht (he ⟨tagLine r m, Nat.lt_succ_of_le (tag_cap _ _)⟩)

theorem reserve_out (r m : Nat) (h : m=0 ∨ 6<m) : reserve r m=0 := by
  simp [reserve,tag_outside _ _ h,sqGap]

end Ternary.Stiltfinch
