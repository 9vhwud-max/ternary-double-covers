import Ternary.OspreyLetters

/-! The last letter would have a mixed cycle: read its weight-two edge in all three positions. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

variable {a c x y z : Fin 5} {P Q U T V J G : Nat}

theorem read_twelve (F : View B a c x y z 4 Q U 0 0 J 0 0 0 0)
    (h : Double B) (m : C B 0=0) (n : C B 1=3) (w : C B 2=12) (t : gap B=0)
    (q : Q≤3) (u : U≤3) (j : J≤3) : False := by
  have v := gap_eq h
  have b := Skylark.weight_scale h
  unfold Skylark.low at b
  have r : C B 3=8 := by omega
  have g := F.mass B F.alone
  rw [F.p₀,F.q₀,F.u₀,F.b₀,F.f₀,F.g₀] at g
  have e := sum_Xi B
  rw [F.sum,F.colC,F.colX,F.colY,F.colZ] at e
  have rest (p) (pa : p≠a) : Xi B p=0 := by
    rcases F.all p with f|f|f|f|f
    · exact (pa f).elim
    · rw [f,F.colC]
    · rw [f,F.colX]
    · rw [f,F.colY]
    · rw [f,F.colZ]
  obtain ⟨o,H⟩ := getHub h m n (show Xi B a=3 by omega) rest
  have off (p) : Xij B p a=0 := (Xij_symm B p a).trans (F.alone p)
  have xy := (Xij_symm B y x).trans F.f₀
  have cz := (Xij_symm B z c).trans F.b₀
  have xc := (Xij_symm B x c).trans F.p₀
  have yc := (Xij_symm B y c).trans F.u₀
  have zx := (Xij_symm B z x).trans F.g₀
  have zy := (Xij_symm B z y).trans F.q₀
  have cases : Q=2 ∨ U=2 ∨ J=2 := by omega
  rcases cases with e|e|e
  · have f : Zinc.Five a y x z c := by
      refine ⟨F.ay,F.ax,F.az,F.ac,F.xy.symm,F.yz,F.cy.symm,F.xz,F.cx.symm,F.cz.symm,?_⟩
      intro i; rcases F.all i with h|h|h|h|h <;> simp [h]
    exact no_mixed_cycle H f r xy (F.q₀.trans e) (yc.trans (by omega)) (off _)
      (.inr ⟨F.g₀.trans (by omega),xc⟩) (off _) cz (off _) (off _)
  · have f : Zinc.Five a y x c z := by
      refine ⟨F.ay,F.ax,F.ac,F.az,F.xy.symm,F.cy.symm,F.yz,F.cx.symm,F.xz,F.cz,?_⟩
      intro i; rcases F.all i with h|h|h|h|h <;> simp [h]
    exact no_mixed_cycle H f r xy (yc.trans e) (F.q₀.trans (by omega)) (off _)
      (.inl ⟨xc,F.g₀.trans (by omega)⟩) (off _) F.b₀ (off _) (off _)
  · have f : Zinc.Five a z c x y := by
      refine ⟨F.az,F.ac,F.ax,F.ay,F.cz.symm,F.xz.symm,F.yz.symm,F.cx,F.cy,F.xy,?_⟩
      intro i; rcases F.all i with h|h|h|h|h <;> simp [h]
    exact no_mixed_cycle H f r cz (zx.trans e) (zy.trans (by omega)) (off _)
      (.inl ⟨F.p₀,F.u₀.trans (by omega)⟩) (off _) F.f₀ (off _) (off _)

end Ternary.Osprey
