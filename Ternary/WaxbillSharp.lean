import Ternary.WaxbillTen

/-! Attainment at the first positive surplus and a global rate of thirteen. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 325000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem ten_histogram (h : Mixed A U) (n : A.length+U.length=33)
    (s : A.length=10) (z : C U 5=0) :
    C A 5=10 ∧ C U 4=0 ∧
    ((C U 0=1 ∧ C U 1=5 ∧ C U 2=16 ∧ C U 3=1) ∨
      (C U 0=3 ∧ C U 1=0 ∧ C U 2=20 ∧ C U 3=0)) := by
  obtain ⟨l,r⟩ := (level33 h n).2.2 s z
  have k := Kokako.size5 A
  have m := Kokako.size5 U
  have g := Kokako.mass5 h
  have e : 12*C A 3+8*C A 4+3*C U 0+2*C U 1=9+4*C U 3 := by omega
  have d : C U 0+2*C U 3≤3 := by
    have y := Nat.add_le_add (Nat.mul_le_mul_left 33 (Nat.le_of_eq g.symm)) (high5 h)
    clear g e
    omega
  have y : 15≤5*C U 0+2*C U 1 := by
    have p := twolayers h
    simp only [Nat.reduceAdd,Nat.reduceMul] at p
    omega
  clear g
  have u : C U 0=1 ∨ C U 0=3 := by
    have := congruence h
    omega
  have j : C U 0+C U 1+C U 2+C U 3=23 := by omega
  have t : C A 3+C A 4=0 := by
    clear n k m s l z j
    omega
  refine ⟨by omega,by omega,?_⟩
  have x : 3*C U 0+2*C U 1=9+4*C U 3 := by omega
  clear n k m s l z t e
  rcases u with a|a
  · left
    have f : C U 3=1 := by omega
    omega
  · right
    have f : C U 3=0 := by omega
    omega

theorem sharp33 :
    (∀ S M : List (Box 5), Mixed S M → S.length+M.length=33 → S.length≤10) ∧
    ∃ S M : List (Box 5), Mixed S M ∧ S.length+M.length=33 ∧ S.length=10 := by
  obtain ⟨S,M,h,u,v⟩ := Kokako.attained5
  exact ⟨fun _ _ h => exclude11 h, S,M,h,v,u⟩

theorem rate13 (h : Mixed A U) :
    13*32 + A.length ≤ 13*(A.length+U.length) := by
  have a := Kokako.tight h
  have b := exclude11 h
  by_cases k : A.length+U.length=34
  · have := credit h
    have := debit h
    by_cases z : C U 5=0 <;> omega
  · omega

end Ternary.Waxbill
