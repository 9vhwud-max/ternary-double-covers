import Ternary.RailMixed

/-! Exact summation on a labelled set of three disjoint pairs. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

abbrev Seats (A : List (Box 6)) (i j k l r s : Fin 6) := Dipper.Layout A i j k l r s

private def mark6 (a x : Fin 6) := if x=a then 1 else 0

theorem all6 (D : Seats A i j k l r s) (x : Fin 6) :
    x=i ∨ x=j ∨ x=k ∨ x=l ∨ x=r ∨ x=s := by
  by_cases e : x=i ∨ x=j ∨ x=k ∨ x=l ∨ x=r ∨ x=s
  · exact e
  have g (p : Fin 6) :
      mark6 i p+mark6 j p+mark6 k p+mark6 l p+mark6 r p+mark6 s p+mark6 x p ≤ 1 := by
    have hi : i≠x := by grind
    have hj : j≠x := by grind
    have hk : k≠x := by grind
    have hl : l≠x := by grind
    have hr : r≠x := by grind
    have hs : s≠x := by grind
    by_cases h0 : p=i
    · simp [mark6,h0,hi,D.ij,D.ik,D.il,D.ir,D.is']
    by_cases h1 : p=j
    · simp [mark6,h1,hj,D.ij.symm,D.jk,D.jl,D.jr,D.js]
    by_cases h2 : p=k
    · simp [mark6,h2,hk,D.ik.symm,D.jk.symm,D.kl,D.kr,D.ks]
    by_cases h3 : p=l
    · simp [mark6,h3,hl,D.il.symm,D.jl.symm,D.kl.symm,D.lr,D.ls]
    by_cases h4 : p=r
    · simp [mark6,h4,hr,D.ir.symm,D.jr.symm,D.kr.symm,D.lr.symm,D.rs]
    by_cases h5 : p=s
    · simp [mark6,h5,hs,D.is'.symm,D.js.symm,D.ks.symm,D.ls.symm,D.rs.symm]
    simp [mark6,h0,h1,h2,h3,h4,h5]
    split <;> decide
  have h := sumI_mono g
  simp only [sumI_add,show ∀ j, sumI (mark6 j)=1 from sumI_delta,show sumI (fun _ : Fin 6 => 1)=6 by rfl] at h
  omega

theorem sum6 (D : Seats A i j k l r s) (F : Fin 6 → Nat) :
    sumI F=F i+F j+F k+F l+F r+F s := by
  have q (p) : F p=F i*mark6 i p+F j*mark6 j p+F k*mark6 k p+
      F l*mark6 l p+F r*mark6 r p+F s*mark6 s p := by
    rcases all6 D p with hp|hp|hp|hp|hp|hp <;> rw [hp] <;>
      simp [mark6,D.ij,D.ik,D.il,D.ir,D.is',D.jk,
        D.jl,D.jr,D.js,D.kl,D.kr,D.ks,
        D.lr,D.ls,D.rs,D.ij.symm,D.ik.symm,D.il.symm,
        D.ir.symm,D.is'.symm,D.jk.symm,D.jl.symm,D.jr.symm,D.js.symm,
        D.kl.symm,D.kr.symm,D.ks.symm,D.lr.symm,D.ls.symm,D.rs.symm]
  have h := congrArg sumI (funext q)
  simp only [sumI_add,sumI_mul,show ∀ j, sumI (mark6 j)=1 from sumI_delta,Nat.mul_one] at h
  exact h

theorem digits (D : Seats A i j k l r s) (b : Box 6) :
    pairs b=wide b i+wide b j+wide b k+wide b l+wide b r+wide b s := by
  rw [←sumI_pairs,sum6 D]

end Ternary.Rail
