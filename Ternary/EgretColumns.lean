import Ternary.EgretCash

/-! The three letter counts at a reciprocal pair. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem zeroY (A : List (Box 6)) (ij : i≠j) (h : Xij A i j=0)
    (z : Xi A j=0) (v : Z) : Y A i j v=0 := by
  have := Y_cap A i j ij v
  omega

theorem centreY (F : Fork A r s) (x : Xi A i=0) (v : Z) :
    Y A i s v≤3 ∧ Y A i s v≠1 := by
  have is' : i≠s := fun e => by subst i; have := F.three; omega
  exact ⟨by have := Y_cap A i s is' v; have := (F.classes x).1; have := F.three; omega,
    Y_ne_one F.double F.a _ x _ _⟩

theorem orient (F : Fork A r s) (x : Xi A i=0) :
    ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧
       Y A i s v=3 ∧ Y A i s w=0 ∧ Y A i s u=0 := by
  have is' : i≠s := fun e => by subst i; have := F.three; omega
  have p := Y_sum A i s is'
  rw [(F.classes x).1,F.three] at p
  obtain ⟨v,t⟩ : ∃ v, Y A i s v=3 := by
    have := centreY F x 0; have := centreY F x 1; have := centreY F x 2
    unfold sum3 at p
    by_cases g : Y A i s 0=3
    · exact ⟨0,g⟩
    by_cases h : Y A i s 1=3
    · exact ⟨1,h⟩
    exact ⟨2,by omega⟩
  obtain ⟨w,u,a,b,c⟩ := other v
  rw [perm3 _ a b c] at p
  exact ⟨v,w,u,a,b,c,t,by omega⟩

theorem Mates.row (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b) (v : Z) :
    col A i v=Y A i r v+Y A i s v+Y A i j v ∧
    (Y A i r v=0 ∨ Y A i r v=2) ∧
    Y A i j v≤4 ∧ Y A i j v≠1 ∧ col A i v%2=1 := by
  have r1 := Y_cap A i r f.ri.symm v
  have r2 := Y_ne_one F.double F.a _ m.left r v
  rw [m.away r f.rj,F.two] at r1
  have t := Y_cap A i j f.ij v
  rw [m.four,m.right] at t
  refine ⟨?_,by omega,by omega,Y_ne_one F.double F.a _ m.left j v,zero_odd F.double (F.source m.left v)⟩
  unfold col Myrtle.first
  rw [f.sum,y_self,zeroY A f.ia (m.away a f.ja.symm) (F.blank a f.ra.symm f.sa.symm),
    zeroY A f.ib (m.away b f.jb.symm) (F.blank b f.rb.symm f.sb.symm)]
  omega

theorem Mates.matrix (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b) :
    ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧ Y A i s v=3 ∧ Y A i j v=2 ∧
      Y A i j w=3 ∧ Y A i j u=3 ∧
      ((col A i v=7 ∧ col A i w=3 ∧ col A i u=3) ∨
       (col A i v=5 ∧ col A i w=5 ∧ col A i u=3) ∨
       (col A i v=5 ∧ col A i w=3 ∧ col A i u=5)) := by
  obtain ⟨v,w,u,p,q,t,x,y,z⟩ := orient F m.left
  have h := Y_sum A i r f.ri.symm
  rw [F.two,m.away r f.rj,perm3 _ p q t] at h
  have k := Y_sum A i j f.ij
  rw [m.right,m.four,perm3 _ p q t] at k
  have := m.row F f v; have := m.row F f w; have := m.row F f u
  exact ⟨v,w,u,p,q,t,x,by omega⟩

end Ternary.Egret
