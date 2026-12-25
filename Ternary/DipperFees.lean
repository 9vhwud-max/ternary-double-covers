import Ternary.DipperView

/-! Row congruences and the price in each of three kinds of row. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

variable {u y : Fin 6}

theorem Arms.lines_sum (H : Arms A s r o) (p : 0<Xij A i j) :
    lineSum A (fun B => C B 1) i + Xi A i=3+2*Xij A i j := by
  have t (k : Fin 6) : Xij A i k=Xij A i j*(if k=j then 1 else 0) := by
    by_cases e : k=j
    · simp [e]
    simp [e,H.unique p e]
  have g := line_total A i
  rw [H.lines,spoke,funext t,sumI_mul,sumI_delta,Nat.mul_one] at g
  exact g

theorem Arms.free_cut (H : Arms A s r o) (e : i≠s) (v : Z) :
    let B := restrictList A i v
    C B 0=0 ∧ 3≤C B 1 ∧ C B 1%2=1 ∧ 29≤2*C B 2+3*C B 1+4*gap B := by
  have a : C (restrictList A i v) 0=0 := by
    have := one_cut A i v; have := H.rest i e; have := H.noPoints; omega
  have h := restrict_double H.double i v
  have := base_price h; have := low_mod h
  exact ⟨a,by omega,by omega,(free h a).2.1⟩

theorem Arms.row_fee (H : Arms A s r o) (e : i≠s) (p : 0<Xij A i j) :
    39≤row2 A i+3*Xij A i j+2*lineSum A gap i := by
  have f := H.lines_sum p
  rw [H.rest i e] at f
  have := (H.free_cut e 0).2.2.2; have := (H.free_cut e 1).2.2.2
  have := (H.free_cut e 2).2.2.2
  simp only [row2,lineSum,sum3] at f ⊢; omega

theorem Arms.upper (H : Arms A s r o) : 24≤row2 A s := by
  have e := H.stem
  have p : 0<Xij A s r := by rw [Xij_symm]; omega
  have l (i : Fin 6) (v : Z) : Y A s i v=Y A s r v*(if i=r then 1 else 0) := by
    by_cases ir : i=r
    · simp [ir]
    rw [ite_eq_right ir,Nat.mul_zero]
    by_cases is' : i=s
    · rw [is',y_self]
    have h := Y_cap A s i (Ne.symm is') v
    rw [H.rest i is',H.unique p ir] at h; omega
  have q (v : Z) : 8≤C (restrictList A s v) 2 := by
    have h := restrict_double H.double s v
    have g := sumY A s v
    have t (i) := l i v
    change sumI (fun i => Y A s i v)=_ at g
    rw [funext t,sumI_mul,sumI_delta,Nat.mul_one] at g
    have u := Y_cap A s r H.rs.symm v
    rw [H.rest r H.rs,Xij_symm,H.stem] at u
    have a := H.centre v
    have := low_mod h
    have w := paid h a
    by_cases z : C (restrictList A s v) 1=0
    · have := w.1 z; omega
    exact w.2 (by omega)
  have := q 0; have := q 1; have := q 2
  simp only [row2,lineSum,sum3]; omega

theorem mean10 {P : Z → Nat} (f : Fresh P) : sum3 P%10=0 := by
  rcases f with g|g <;> omega

theorem Layout.round (D : Layout A i j k l u y) (H : Arms A s r o) :
    row2 A i%10=(Xij A k l+Xij A u y)%10 := by
  obtain ⟨p,q,g,t⟩ := D.fresh H
  rw [D.sum H]
  have := mean10 p; have := mean10 q; have := mean10 g; have := mean10 t
  omega

end Ternary.Dipper
