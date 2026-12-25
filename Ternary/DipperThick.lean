import Ternary.DipperSignal

/-! Neither kind of letter allows a two-hit edge between blanks. -/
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

theorem Arms.no_two (H : Arms A s r o) (E : C A 4=18) (D : Layout A i j k l r s)
    (x : Xij A k l=4) (v : Z) : edge A i k r v≠2 := by
  have blankK := H.blank D.cut k D.jk.symm D.ks v
  have blankL := H.blank D.cut l D.jl.symm D.ls v
  have blankR := H.blank D.cut r D.jr.symm D.rs v
  have h := restrict_double H.double i v
  have cut := H.cuts E D.ir D.is' v
  dsimp only at cut
  obtain ⟨a,c,x',y,z,F⟩ := D.view H v
  rcases cut with ⟨m,⟨n,b⟩|⟨n,b⟩⟩
  · have g := F.high h m n blankK blankL blankR (H.no_anchor E D.ir D.is' n)
    rw [b] at g
    have p := H.fixed ⟨D.ik,D.il,D.kl⟩ D.left
    rw [x] at p
    have q (w : Z) : edge A i k l w≠1 := by
      obtain ⟨u,C,X,Y,W,G⟩ := D.view H w
      rw [←G.p₀]
      exact no_one (restrict_double H.double i w)
        (Nat.le_trans (Nat.le_of_eq (H.free_cut D.is' w).1) (by decide))
        (G.colC.trans (H.blank D.cut k D.jk.symm D.ks w))
        (G.colX.trans (H.blank D.cut l D.jl.symm D.ls w)) G.cx
    have f := D.sum H
    rw [H.tight E,x,H.stem,scale,ite_eq_right D.ir,ite_eq_right D.is'] at f
    obtain ⟨u,t,e,w⟩ := D.fresh H
    intro r₂
    exact close g r₂ (another u t e w (by omega) r₂) (four_only p q v)
  rw [←F.u₀]
  exact no_tiny h m n b (F.colC.trans blankK) (F.colY.trans blankR) F.cy

theorem Arms.force (H : Arms A s r o) (E : C A 4=18) (D : Layout A i j k l r s)
    (x : Xij A k l=4) (q : 0<count A i r k) (v : Z) :
    3≤packet A i r k v := by
  have n := H.no_two E D x v
  have z := (D.clear H).1
  rw [edge_symm,edge_eq A ⟨D.ir,D.ik,D.kr.symm⟩ ((Xij_symm A r k).trans z)] at n
  have := packet_range H.toHub (H.five ⟨D.ir,D.ik,D.kr.symm⟩ q) v
  omega

end Ternary.Dipper
