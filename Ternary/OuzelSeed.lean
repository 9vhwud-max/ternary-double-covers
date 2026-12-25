import Ternary.OuzelCompanion

/-! Six matched directions share the same companion constraint. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

structure Seed (A : List (Box 6)) : Prop where
  h : Double A
  t : C A 3=20
  twin : Twins A
  star : StarOrZero A
  unique : ∀ {i j k}, 0<Xij A i j → k≠j → Xij A i k=0
  five : ∀ {i j k}, Distinct i j k → 0<count A i j k → Five A i j k

theorem Seed.clear (B : Seed A) (p : 0<Xij A i j)
    (k : Fin 6) (ik : i≠k) (jk : j≠k) :
    Xij A i k=0 ∧ Xij A j k=0 ∧ count A i j k=0 := by
  have u : 0<Xij A j i := by rw [Xij_symm]; exact p
  have ij : i≠j := by intro e; simp [Xij,e] at p
  refine ⟨B.unique p jk.symm,B.unique u ik.symm,?_⟩
  by_cases e : count A i j k=0
  · exact e
  have := (B.five ⟨ij,ik,jk⟩ (by omega)).1.a; omega

theorem Seed.part (B : Seed A) (p : 0<Xij A i j)
    (z : Xi A i=0) (w : ∀ v, Y A i j v≤3) : Clean A (pack i j) := by
  have ij : i≠j := by intro e; simp [Xij,e] at p
  exact pack_clean B.h B.twin B.star ij z w (B.clear p)

structure Frame (A : List (Box 6)) (i j k l r s : Fin 6) : Prop
    extends Dipper.Layout A i j k l r s where
  x : Xij A i j=4
  y : Xij A k l=4
  blanks : ∀ u, u≠s → Xi A u=0
  kind : (C A 0=0 ∧ C A 1=3 ∧ C A 2=11 ∧ Xi A s=3 ∧ Xij A r s=3) ∨
         (C A 0=2 ∧ C A 1=0 ∧ C A 2=12 ∧ Xi A s=0 ∧ Xij A r s=4)

theorem Frame.flip (D : Frame A i j k l r s) : Frame A j i k l r s :=
  ⟨D.toLayout.flip,(Xij_symm A j i).trans D.x,D.y,D.blanks,D.kind⟩

theorem Frame.deg (D : Frame A i j k l r s) (B : Seed A) (u : Fin 6) :
    degree2 A u ≤ 4 := by
  have d {v w : Fin 6} (a : 0<Xij A v w) (b : Xij A v w≤4) :
      degree2 A v≤4 ∧ degree2 A w≤4 := by
    have c : 0<Xij A w v := by rw [Xij_symm]; exact a
    have U : degree2 A v=Xij A v w := degree_unique rfl (fun _ h => B.unique a h)
    have V : degree2 A w=Xij A v w := degree_unique (Xij_symm A w v) (fun _ h => B.unique c h)
    omega
  have e := d D.cut (Nat.le_of_eq D.x)
  have f := d D.left (Nat.le_of_eq D.y)
  have g := d D.right (by have := D.kind; omega)
  rcases all6 D.toLayout u with p|p|p|p|p|p <;> rw [p] <;> omega

theorem Frame.low (D : Frame A i j k l r s) (B : Seed A) (u v : Fin 6) :
    3*C A 0+6*C A 1+4*(degree2 A u+degree2 A v)<54 := by
  have := D.deg B u
  have := D.deg B v
  rcases D.kind with a|a <;> omega

end Ternary.Ouzel
