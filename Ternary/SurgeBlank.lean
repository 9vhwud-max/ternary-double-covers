import Ternary.SurgeSolo

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : Nat} {L : List (Box (n+1))}

def trace (L : List (Box (n+1))) (y : Window n) := count L (none,y)

def flat (L : List (Box (n+1))) (y : Window n) :=
  if trace L y = 0 ∧ ∀ i : Fin n, field L i.succ (none,y) % 2 = 0 then 1 else 0

private def blocked (L : List (Box (n+1))) (i : Fin n) (y : Window n) :=
  if field L i.succ (none,y) % 2 = 1 then emptyAt L (none,y) else 0

private theorem cost (h : Double L) (i : Fin n) :
    6*census 1 1 (blocked L i) ≤ census 1 1 (trace L) := by
  have line (y : Window n) : 6*allAt i (blocked L i) y ≤ allAt i (trace L) y := by
    have e (u) : field L i.succ (none,put y i u) = field L i.succ (none,y) :=
      field_self L (none,y) i.succ u
    by_cases o : field L i.succ (none,y) % 2 = 1
    · have a : allAt i (blocked L i) y = allAt i.succ (emptyAt L) (none,y) := by
        simp only [allAt,sum4,sum3,blocked,e,o,ite_true];rfl
      rw [a]
      exact Nat.le_trans (Nat.mul_le_mul_left 6 (odd_unique h i.succ (none,y) o))
        (odd_line_mass h (none,y) i.succ o)
    simp [allAt,sum4,sum3,blocked,e,o]
  have a := census_mono 1 1 line
  rw [census_mul,average,average] at a;omega

private theorem six (h : Double L) (y : Window n) :
    6 ≤ 6*flat L y + 3*trace L y + 6*sumI (fun i => blocked L i y) := by
  have p : trace L y % 4 + 2*carry L (none,y) = 2 := carry_formula h _
  by_cases z : trace L y = 0
  · by_cases e : ∀ i : Fin n, field L i.succ (none,y) % 2 = 0
    · rw [flat,ite_eq_left ⟨z,e⟩];omega
    obtain ⟨i,t⟩ : ∃ i : Fin n, field L i.succ (none,y) % 2 = 1 := by
      apply Classical.byContradiction; intro a
      exact e (fun i => by have k : field L i.succ (none,y) % 2 ≠ 1 := fun f => a ⟨i,f⟩;omega)
    have m := sumI_ge (fun j => blocked L j y) i
    have b : blocked L i y = 1 := by change count L (none,y) = 0 at z;simp [blocked,t,emptyAt,z]
    rw [b] at m;omega
  omega

theorem mass (L : List (Box (n+1))) :
    census 1 1 (trace L) = 2^n*(oddSlice L 0 none).length := by
  have a : trace L = count (oddSlice L 0 none) := by
    funext y;rw [oddSlice_count];cases n <;> rfl
  rw [a,census_count]

/-- No restriction on the multiplicities of the star slice.
Each blocking direction costs six marks on its own four-point line. -/
theorem sparse (h : Double L) :
    6*4^n ≤ 6*census 1 1 (flat L) + (n+3)*(2^n*(oddSlice L 0 none).length) := by
  have a := census_mono 1 1 (six h)
  simp only [census_const,show 1+3*1=4 by rfl,census_add,census_mul,census_sumI] at a
  have f (d k : Nat) : sumI (fun _ : Fin d => k) = d*k := by
    induction d with
    | zero => simp [sumI]
    | succ d ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]
  have b := sumI_mono (cost h)
  rw [sumI_mul,f] at b
  rw [←mass,Nat.add_mul];omega

end Ternary.Surge
