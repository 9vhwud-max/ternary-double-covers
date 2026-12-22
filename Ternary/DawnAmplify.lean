import Ternary.DawnInsert

/-! Iterated replacement has positive net cost even after charging
one full unit per occurrence. No additive constant repairs the
support estimate on general rooted lists. -/
namespace Ternary.Dawn
open CometCore Lift

theorem five : bill (openCycle 4) = 278 ∧ (openCycle 4).length = 9 := by
  have a := billOpen 4
  rw [lenOpen] at a ⊢
  omega

theorem grow {r : Nat} {b v : Box r} {L : List (Box r)}
    (h : Rooted (b::L) [v]) :
    ∃ A : List (Box (r+5)), ∃ u : Box (r+5), Rooted A [u] ∧
      A.length = (b::L).length + 8 ∧
      bill A = 278*2^r + 32*bill (b::L) := by
  have a := insertRooted (rootedOpen 4) h
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp
    (show (tensor [root 4] [v]).length = 1 by simp [len_tensor])
  rw [hu] at a
  refine ⟨_,u,a,?_,?_⟩
  · rw [insertLen,five.2,List.length_cons];omega
  · rw [insertBill (rootedOpen 4) (apartCycle 4),five.1]

/-- Exact amplification, starting from a single point with no double region.
The induction does not assert that the resulting lists are prime. -/
theorem amplify (s : Nat) :
    ∃ A : List (Box (5*s)), ∃ u : Box (5*s), Rooted A [u] ∧
      A.length = 8*s + 1 ∧ 16*bill A = 139*s*2^(5*s) := by
  induction s with
  | zero =>
    refine ⟨[(() : Box 0)],(),?_,rfl,rfl⟩
    exact ⟨by decide,fun x => by cases x;decide,fun x => by cases x;decide⟩
  | succ s ih =>
    obtain ⟨A,u,h,k,y⟩ := ih
    cases A with
    | nil => simp at k
    | cons b L =>
      obtain ⟨B,v,a,e,f⟩ := grow h
      rw [Nat.mul_succ]
      exact ⟨B,v,a,by omega,by rw [f,Nat.pow_add];grind⟩

theorem noAdditive (K : Nat) :
    ∃ d, ∃ A : List (Box d), ∃ u : Box d, Rooted A [u] ∧
      (A.length + K)*2^d < bill A := by
  let s := 2*(K+1)
  obtain ⟨A,u,h,k,y⟩ := amplify s
  have a : 16*(A.length + K) < 139*s := by unfold s at *;omega
  have z := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos (5*s))
  exact ⟨_,A,u,h,by rw [Nat.mul_assoc] at z;omega⟩

theorem tenAxes :
    ∃ A : List (Box 10), ∃ u : Box 10, Rooted A [u] ∧
      A.length = 17 ∧ bill A = 17792 ∧ A.length*2^10 < bill A := by
  obtain ⟨A,u,h,k,y⟩ := amplify 2
  exact ⟨A,u,h,k,by omega,by omega⟩

end Ternary.Dawn
