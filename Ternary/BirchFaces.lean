import Ternary.BirchStability

/-! Consequences for optimal and near-optimal four-faces. -/
namespace Ternary.Birch
open Lower Chart Joint Zinc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Xylem

theorem pull {d : Nat} (i : Fin (d+1)) (p : Fin d) :
    ∃ j, i ≠ j ∧ Keeps i j p := by
  induction d with
  | zero => exact Fin.elim0 p
  | succ d ih =>
    cases i using Fin.cases with
    | zero => exact ⟨p.succ,Ne.symm (Fin.succ_ne_zero p),fun _ => rfl⟩
    | succ i =>
      cases p using Fin.cases with
      | zero => exact ⟨0,Fin.succ_ne_zero _,fun _ => rfl⟩
      | succ p =>
        obtain ⟨j,ne,hj⟩ := ih i p
        exact ⟨j.succ,fun h => ne (Fin.succ_inj.mp h),fun b => hj b.2⟩

theorem axis9 {A : List (Box 4)} (h : Double A) (m : A.length = 21) :
    ∃ p, Xi A p = 9 := by
  have u := optimal_four_support h m
  rw [← table_prof] at u
  rcases u with e|e|e|e
  · refine ⟨0,?_⟩
    have g : Xi A 0 = (table A).1.1.1.2 := (freq_one A 0).symm
    rw [g,e]
  · refine ⟨1,?_⟩
    have g : Xi A 1 = (table A).1.1.2.1 := (freq_one A 1).symm
    rw [g,e]
  · refine ⟨2,?_⟩
    have g : Xi A 2 = (table A).1.2.1.1 := (freq_one A 2).symm
    rw [g,e]
  · refine ⟨3,?_⟩
    have g : Xi A 3 = (table A).2.1.1.1 := (freq_one A 3).symm
    rw [g,e]

variable {L : List (Box 5)}

/-- This restriction is independent of the size of the parent. -/
theorem all_faces (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hc : C L 2 ≤ 11) (i : Fin 5) (v : Fin 3) : 22 ≤ (restrictList L i v).length := by
  have g := restrict_double h i v
  have := four_exact.2 _ g
  apply Nat.le_of_not_gt
  intro sm
  obtain ⟨p,hp⟩ := axis9 g (by omega)
  obtain ⟨j,hij,hj⟩ := pull i p
  obtain ⟨s,f,u⟩ := charge h ha hb
  have := u.column hij
  have e := Y_cap L i j hij v
  rw [one_eq L v hij hj,hp] at e
  omega

def size (L : List (Box 5)) (i : Fin 5) :=
  sum3 (fun v => (restrictList L i v).length)

def exactCuts (L : List (Box 5)) (i : Fin 5) :=
  if size L i = 66 then 1 else 0

theorem total_size (L : List (Box 5)) :
    sumI (size L) = 5*C L 0 + 6*C L 1 + 7*C L 2 + 8*C L 3 + 9*C L 4 + 10*C L 5 := by
  have e := Yarrow.sections (fun _ => 1) L
  rw [sum5 L (fun k => (4+1-k)*1+2*k*1)] at e
  simp only [total_const,Nat.one_mul] at e
  exact e

theorem exact_faces (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hc : C L 2 ≤ 11) (i : Fin 5) : 66 ≤ size L i ∧
    (size L i = 66 → ∀ v, (restrictList L i v).length = 22) := by
  have := all_faces h ha hb hc i 0
  have := all_faces h ha hb hc i 1
  have := all_faces h ha hb hc i 2
  simp only [size,sum3]
  refine ⟨by omega,?_⟩
  intro e v
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem number (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hc : C L 2 ≤ 11) : 335 ≤ sumI (size L) + sumI (exactCuts L) := by
  have e := sumI_mono (fun i => show 67 ≤ size L i + exactCuts L i by
    have := (exact_faces h ha hb hc i).1; unfold exactCuts; split <;> omega)
  rw [sumI_add] at e
  exact e

theorem pivot (h : Double L) (g : Exceptional L) :
    (∃ i, ∀ v, (restrictList L i v).length = 22) ∨
    (C L 2 = 8 ∧ C L 3 = 14 ∧ ∀ i, size L i = 67) := by
  obtain ⟨m,a,b,c⟩ := g
  have hc : C L 2 ≤ 11 := by omega
  by_cases t : ∃ i, size L i = 66
  · obtain ⟨i,hi⟩ := t
    exact .inl ⟨i,(exact_faces h a b hc i).2 hi⟩
  have big (i) : 67 ≤ size L i := by
    have := (exact_faces h a b hc i).1
    have : size L i ≠ 66 := fun e => t ⟨i,e⟩
    omega
  have total := total_size L
  have := vol5 h
  have := size5 L
  have lo : 335 ≤ sumI (size L) := sumI_mono (fun i => big i)
  have key : C L 2 = 8 ∧ C L 3 = 14 ∧ sumI (size L) = 335 := by omega
  refine .inr ⟨key.1,key.2.1,fun i => ?_⟩
  have e := sumI_mono (fun j => show 67+(size L i-67)*(if j=i then 1 else 0) ≤ size L j by
    by_cases hij : j=i
    · have := big i; simp [hij]; omega
    simpa [hij] using big j)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,key.2.2] at e
  change 335+(size L i-67) ≤ 335 at e
  have := big i
  omega

end Ternary.Birch
