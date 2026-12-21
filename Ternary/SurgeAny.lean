import Ternary.SurgeSink

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : Nat} {L : List (Box (n+1))}

def rawTest (L : List (Box (n+1))) (y : Window n) :=
  if trace L y = 2 ∧ field L 0 (none,y) % 2 = 1 then 1 else 0

private theorem gain (h : Double L) (y : Window n) :
    2*trace L y + 6*flat L y + 2*rawTest L y ≤
      count L (none,y) + (count L (some 0,y) + count L (some 1,y) + count L (some 2,y)) := by
  have b : 2*trace L y ≤ allAt 0 (count L) (none,y) :=
    (on_line h 0 (none,y) none).1
  have p (o : field L 0 (none,y) % 2 = 1) := odd_line_mass h (none,y) 0 o
  change _ ≤ allAt 0 (count L) (none,y)
  by_cases a : flat L y = 1
  · obtain ⟨z,o,_⟩ := flatOdd h a
    have := p o
    rw [←show trace L y = count L (none,y) from rfl] at z
    unfold rawTest;split <;> omega
  have b0 : flat L y = 0 := ite_eq_right (fun t => a (ite_eq_left t))
  unfold rawTest
  split
  · rename_i q;have := p q.2;omega
  omega

/-- Neither a component bound nor a sink condition is required. -/
theorem universal (h : Double L) :
    6*4^n + 2*census 1 1 (rawTest L) ≤
      2^n*(2*L.length + (n+1)*(oddSlice L 0 none).length) := by
  have p : 2*census 1 1 (trace L) + 6*census 1 1 (flat L) +
      2*census 1 1 (rawTest L) ≤ census 1 1 (count L) := by
    conv => rhs; rw [census]
    simp only [Nat.one_mul,←census_mul,←census_add]
    exact census_mono 1 1 (gain h)
  rw [mass,census_count,Nat.pow_succ,Nat.mul_assoc] at p
  have s := sparse h
  rw [Nat.add_mul] at s
  rw [Nat.mul_add,Nat.mul_left_comm (2^n) (n+1),Nat.add_mul]
  omega

theorem unrestricted (h : Double L)
    (few : (n+1)*(oddSlice L 0 none).length ≤ 2*2^n) : 2^(n+1) ≤ L.length := by
  have a := universal h
  rw [show (4:Nat)=2*2 by rfl,Nat.mul_pow,Nat.mul_left_comm 6] at a
  have b := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) a)
    (by exact Nat.two_pow_pos n)
  rw [Nat.pow_succ];omega

end Ternary.Surge
