import Ternary.OuzelPieces

/-! Every transversal pair occurs in a block of five. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

abbrev Light (A : List (Box 6)) :=
  ∀ u v, 3*C A 0+6*C A 1+4*(degree2 A u+degree2 A v)<54

theorem Seed.fill (B : Seed A) (e : Light A) (D : Dipper.Layout A i j k l r s) :
    5≤count A i k r+count A i k s := by
  obtain ⟨u,U,n⟩ := companion B.h D.ik (B.unique D.cut D.jk.symm) (e i k)
  have t := B.five U n
  have a : u≠j := by
    intro z; subst u; have := t.1.a; have := D.cut; omega
  have c : u≠l := by
    intro z; subst u; have := t.1.c; rw [Xij_symm] at this; have := D.left; omega
  have q := t.2.1
  rw [count23] at q
  rcases all6 D u with p|p|p|p|p|p
  · exact False.elim (U.1 p.symm)
  · exact False.elim (a p)
  · exact False.elim (U.2.2 p)
  · exact False.elim (c p)
  · rw [p] at q; omega
  · rw [p] at q; omega

theorem Frame.choose (D : Frame A i j k l r s) (B : Seed A) :
    count A i k r=5 ∨ count A j k r=5 := by
  have h := B.fill (D.low B) D.toLayout.rotate.rotate
  rw [count23 A k r i,count12 A k i r,count23 A k r j,count12 A k j r] at h
  by_cases z : 0<count A i k r
  · exact Or.inl (B.five ⟨D.ik,D.ir,D.kr⟩ z).2.1
  exact Or.inr (B.five ⟨D.jk,D.jr,D.kr⟩ (by omega)).2.1

structure Latin (A : List (Box 6)) (i j k l r s : Fin 6) : Prop
    extends Frame A i j k l r s where
  tijk : count A i j k=0
  tijl : count A i j l=0
  tijr : count A i j r=0
  tijs : count A i j s=0
  tikl : count A i k l=0
  tikr : count A i k r=5
  tiks : count A i k s=0
  tilr : count A i l r=0
  tils : count A i l s=5
  tirs : count A i r s=0
  tjkl : count A j k l=0
  tjkr : count A j k r=0
  tjks : count A j k s=5
  tjlr : count A j l r=5
  tjls : count A j l s=0
  tjrs : count A j r s=0
  tklr : count A k l r=0
  tkls : count A k l s=0
  tkrs : count A k r s=0
  tlrs : count A l r s=0

end Ternary.Ouzel
