import Ternary.CurlewTax

/-! An equality cut at a blank would leave some axes uncovered. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
structure Five (A : List (Box 6)) : Prop where
  double : Double A
  a : C A 0=0
  b : C A 1=7
  c : C A 2=5

theorem Five.blank (F : Five A) (z : Xi A i=0) :
    1≤spoke A i ∧ 12≤dues A i := by
  have g := sheet F.double F.a i
  rw [F.b,F.c,z] at g
  obtain ⟨low,fee,sharp⟩ := g.zero
  refine ⟨by omega,?_⟩
  by_cases d : 12≤dues A i
  · exact d
  obtain ⟨e,l⟩ := sharp (by omega)
  have P := pins F.double F.a z (by rw [F.b]; omega)
  have p : spoke A i=1 := by omega
  obtain ⟨r,ir⟩ := find_odd (Xij A i) (show spoke A i%2=1 by omega)
  have : Xij A i r≤1 := by have := sp A i r; omega
  have x : Xij A i r=1 := by omega
  have ne : i≠r := by intro u; subst r; rw [diag] at x; omega
  have := P.mod r
  have := not_penultimate F.double F.a r
  have := Xi_no_one F.double F.a r
  have y := F.b
  have l' (v) := (l v).2
  rcases show Xi A r=7 ∨ Xi A r=4 by omega with h|h
  · have := P.solid ne (by omega) l'
    have := taxes F.double F.a F.b F.c h; omega
  obtain ⟨k,ik,rk,_,p',away⟩ := P.fork ne (by omega) l'
  have q (j) : 2+2*(if j=r then 1 else 0)≤
      Xi A j+2*(if j=i then 1 else 0)+2*(if j=k then 1 else 0) := by
    by_cases jr : j=r
    · subst j; split <;> omega
    rw [ite_eq_right jr]
    by_cases ji : j=i
    · rw [ite_eq_left ji]; omega
    by_cases jk : j=k
    · rw [ite_eq_left jk]; omega
    have u := union A (Ne.symm jr)
    rw [F.c,away j ji jk] at u
    have s := sheet F.double F.a j
    have t := Xi_no_one F.double F.a j
    by_cases v : Xi A j=0
    · rw [v,F.b] at s; have := s.zero; omega
    omega
  have Q := sumI_mono q
  simp only [sumI_add,sumI_mul,sumI_delta,sum_Xi,Wagtail.p_one] at Q
  omega

end Ternary.Curlew
