import Ternary.StiltSeven

/-! Incidences at one or two named axes and the surviving coordinates. -/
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
theorem diag (A : List (Box 6)) (i : Fin 6) : Xij A i i=0 := by simp [Xij]

theorem sp (A : List (Box 6)) (i j : Fin 6) : Xij A i j≤spoke A i :=
  sumI_ge _ _

theorem sp_sum (A : List (Box 6)) : sumI (spoke A)=2*C A 2 := sum_Xij A

theorem one_edge (A : List (Box 6)) (h : Xij A i j=spoke A i)
    (ne : k≠j) : Xij A i k=0 := by
  have t : Xij A i k+Xij A i j≤spoke A i := sum_two_le _ ne
  omega

theorem spoke_of (A : List (Box 6)) (h : ∀ k, k≠j → Xij A i k=0) :
    spoke A i = Xij A i j := by
  have e : Xij A i = fun k => if k=j then Xij A i j else 0 := by
    funext k; by_cases t : k=j
    · simp [t]
    simp [t,h k t]
  rw [spoke,e,single]; simp

theorem union (A : List (Box 6)) (rs : r≠s) :
    spoke A r+spoke A s≤C A 2+Xij A r s := by
  rw [← inc_two,← inc_two]
  unfold inc C Xij
  rw [ite_eq_right rs,← total_plus,← total_plus]
  apply total_le
  intro x _
  have p := wide_bit x r; have q := wide_bit x s
  unfold wide at p q
  split <;> grind

theorem empty (h : Double A) (a : C A 0=0) (x : Xi A i=0) (v : Z) :
    dots A i v=0 ∧ 3≤col A i v ∧ col A i v%2=1 := by
  have f := sheet h a i
  have y := f.cap v; have m := f.get v
  have u := m.zero; have := m.par
  omega

theorem lift_axis (i : Fin 6) (x : Fin 5) : ∃ j, i≠j ∧ drop i j=x := by
  have a : ∀ i : Fin 6, ∃ r s j, r≠s ∧ r≠i ∧ s≠i ∧ r≠j ∧ s≠j ∧ i≠j := by
    decide +kernel
  obtain ⟨r,s,j,rs,ri,si,rj,sj,ij⟩ := a i
  obtain ⟨k,l,f⟩ := complete rs ri si rj sj ij
  rcases f.five x with e|e|e|e|e
  · exact ⟨j,ij,e.symm⟩
  · exact ⟨k,f.ia,e.symm⟩
  · exact ⟨r,ri.symm,e.symm⟩
  · exact ⟨s,si.symm,e.symm⟩
  · exact ⟨l,f.ib,e.symm⟩

end Ternary.Curlew
