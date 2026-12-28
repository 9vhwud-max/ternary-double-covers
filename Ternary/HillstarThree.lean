import Ternary.HillstarCaps

/-! Surplus per ordinary occurrence and a rounded three-dimensional tariff. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

theorem one {A U : List (Box 1)} (h : Mixed A U) :
    6+A.length ≤ 3*(A.length+U.length) := by
  have q := triangle h
  have z := mass1 h
  rw [size1 A,size1 U]
  omega

theorem two {A U : List (Box 2)} (h : Mixed A U) :
    16+A.length ≤ 4*(A.length+U.length) ∧
    (A.length+U.length=5 → 4≤A.length → C A 2=4 ∧ C U 0=1) := by
  have q := triangle h
  have w := twolayers h
  have z := mass2 h
  simp only [Nat.reduceAdd,Nat.reduceMul] at w
  rw [size2 A,size2 U]
  omega

theorem plane {A U : List (Box 3)} (h : Mixed A U) :
    9*C A 0+10*C A 1+8*C A 2+18*C U 0+12*C U 1 ≥ 54 ∧
    C A 2+6*C A 3+4*C U 2+24*C U 3 ≤ 36 := by
  have w := twolayers h
  have v := mix_hi h (fun B => C B 2) (fun B => 4*C B 2) 4 (fun _ _ h' => cap2 h')
  simp only [Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at v w
  omega

theorem tariff {A U : List (Box 3)} (h : Mixed A U) :
    90 ≤ 15*C A 0+18*C A 1+12*C A 2 + (30*C U 0+20*C U 1) := by
  have w := (plane h).1
  have m := mass3 h
  have t := triangle h
  by_cases y : C A 0+2*C U 0=2
  · by_cases e : C A 1=0
    · by_cases p : C U 1=1
      · omega
      · omega
    · omega
  · omega

theorem three {A U : List (Box 3)} (h : Mixed A U) :
    48+A.length ≤ 6*(A.length+U.length) ∧
    (A.length+U.length=9 → 6≤A.length → C A 3=6 ∧ C U 0=3) := by
  have w := plane h
  have z := mass3 h
  have q := triangle h
  have f := tariff h
  have t := cap3 h
  rw [size3 A,size3 U]
  by_cases a : C U 3=0
  · have g : C A 3=0 ∨ C A 3=1 ∨ C A 3=2 ∨ C A 3=3 ∨
        C A 3=4 ∨ C A 3=5 ∨ C A 3=6 := by omega
    rcases g with e|e|e|e|e|e|e <;> omega
  · omega

end Ternary.Hillstar
