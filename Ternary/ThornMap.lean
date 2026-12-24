import Ternary.ThornResidual
import Ternary.ThornTogether

/-! All projections of one marked five-dimensional minimum. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def stamp0 (u : Grid) : Part :=
  ⟨(u.1.1.1.1.2,u.1.1.2.2.1),
   (u.1.2.1.1.2,u.1.2.2.2.1),
   (u.2.1.1.1.2,u.2.1.2.2.1),
   (u.2.2.1.1.2,u.2.2.2.2.1)⟩

theorem shape0 (u : Grid) :
    (stamp0 u).fits (gather u) ∧
    (stamp0 u).A (gather u)=tri (Cedar.project u 0).1 ∧
    (stamp0 u).B (gather u)=tri (Cedar.project u 0).2 := by
  change _ ∧ _ = tri (l400 u.1,l400 u.2) ∧ _ = tri (l401 u.1,l401 u.2)
  simp only [P0,Part.fits,Col.fits,gather,pack3,c30,c31,c32,c33,stamp0,Part.A,Part.B,
    Col.projectA,Col.projectB,tri,pack2,c20,c21,c22,l400,l401,Mat.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

def stamp1 (u : Grid) : Part :=
  ⟨(u.1.1.1.2.1,u.1.1.2.1.2),
   (u.1.2.1.2.1,u.1.2.2.1.2),
   (u.2.1.1.2.1,u.2.1.2.1.2),
   (u.2.2.1.2.1,u.2.2.2.1.2)⟩

theorem shape1 (u : Grid) :
    (stamp1 u).fits (gather u) ∧
    (stamp1 u).A (gather u)=tri (Cedar.project u 1).1 ∧
    (stamp1 u).B (gather u)=tri (Cedar.project u 1).2 := by
  change _ ∧ _ = tri (l410 u.1,l410 u.2) ∧ _ = tri (l411 u.1,l411 u.2)
  simp only [P0,Part.fits,Col.fits,gather,pack3,c30,c31,c32,c33,stamp1,Part.A,Part.B,
    Col.projectA,Col.projectB,tri,pack2,c20,c21,c22,l410,l411,Mat.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

def stamp2 (u : Grid) : Part :=
  ⟨(u.1.1.2.1.1,u.1.1.1.2.2),
   (u.1.2.2.1.1,u.1.2.1.2.2),
   (u.2.1.2.1.1,u.2.1.1.2.2),
   (u.2.2.2.1.1,u.2.2.1.2.2)⟩

theorem shape2 (u : Grid) :
    (stamp2 u).fits (gather u) ∧
    (stamp2 u).A (gather u)=tri (Cedar.project u 2).1 ∧
    (stamp2 u).B (gather u)=tri (Cedar.project u 2).2 := by
  change _ ∧ _ = tri (l420 u.1,l420 u.2) ∧ _ = tri (l421 u.1,l421 u.2)
  simp only [P0,Part.fits,Col.fits,gather,pack3,c30,c31,c32,c33,stamp2,Part.A,Part.B,
    Col.projectA,Col.projectB,tri,pack2,c20,c21,c22,l420,l421,Mat.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

variable {L : List (Box 5)} {v : Fin 3}

theorem Marked.shared (h : Marked L v) :
    Shared (matrix L) (stamp0 (grid L)) (stamp1 (grid L)) (stamp2 (grid L)) := by
  have s0 := shape0 (grid L)
  have a0 := h.seen 0 (by decide) s0.1 s0.2.1 s0.2.2
  have s1 := shape1 (grid L)
  have a1 := h.seen 1 (by decide) s1.1 s1.2.1 s1.2.2
  have s2 := shape2 (grid L)
  have a2 := h.seen 2 (by decide) s2.1 s2.2.1 s2.2.2
  apply Thorn.shared a0 a1 a2 h.mass
  all_goals
    simp only [P0,Split,matrix,gather,pack3,c31,c32,stamp0,stamp1,stamp2]
    repeat' first | rfl | constructor | omega

/-- All actual support tables collapse to the same sixteen counts. -/
theorem Marked.collapse (h : Marked L v) : matrix L=wished := by
  obtain ⟨y,z,a⟩ := h.pivot
  have t := h.shared
  apply conclude a (h.across t) t
  · rw [matrix,gather_hist]
    exact eligible_hist h.cover h.count
  · rw [matrix,gather_hist]
    exact vol5 h.cover

end Ternary.Thorn
