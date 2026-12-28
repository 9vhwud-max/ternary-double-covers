import Ternary.HillstarEight
import Ternary.Sharp

/-! The exact linear surplus per ordinary box through four axes. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

def rate (d : Nat) := max 3 (2*d)

theorem surplus (h : Mixed S M) (lo : 0<d) (hi : d≤4) :
    rate d * 2^d + S.length ≤ rate d * (S.length+M.length) := by
  have k : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases k with rfl|rfl|rfl|rfl
  · exact one h
  · exact (two h).1
  · exact (three h).1
  · exact four h

/-- The twisted cycles attain the rate on two, three and four axes. -/
theorem attained (d : Nat) (lo : 0<d) :
    ∃ A U : List (Box d), Mixed A U ∧ A.length=rate d ∧ A.length+U.length=2^d+1 := by
  by_cases x : d=1
  · subst d
    refine ⟨[(.omitOne 0,()),(.omitOne 1,()),(.omitOne 2,())],[],?_,rfl,rfl⟩
    rintro ⟨i,⟨⟩⟩
    revert i
    decide
  · have r : rate d=2*d := by unfold rate; omega
    obtain ⟨_,_,p,q⟩ := Ternary.sharp d lo
    exact ⟨Cycle.wide d,Cycle.masks d,p,by rw [Cycle.len_wide,r],q⟩

theorem best {q : Nat} (lo : 0<d) (hi : d≤4) :
    (∀ A U : List (Box d), Mixed A U →
      q*2^d + A.length ≤ q*(A.length+U.length)) ↔ rate d≤q := by
  constructor
  · intro e
    obtain ⟨A,U,v,h,t⟩ := attained d lo
    have b := e A U v
    rw [t,Nat.mul_add,Nat.mul_one] at b
    omega
  · intro qd A U h
    have p := surplus h lo hi
    have t : 2^d ≤ A.length+U.length := by
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) p)
        (by unfold rate; omega)
    have v := Nat.mul_le_mul_left (q-rate d) t
    rw [Nat.sub_mul,Nat.sub_mul] at v
    have r := Nat.mul_le_mul_right (A.length+U.length) qd
    omega

end Ternary.Hillstar
