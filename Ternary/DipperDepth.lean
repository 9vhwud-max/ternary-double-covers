import Ternary.DipperThick

/-! Eliminate all four possible fresh edges at the stem. -/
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

theorem Layout.swap (D : Layout A i j k l r s) : Layout A k l i j r s :=
  ⟨D.kl,D.ik.symm,D.jk.symm,D.kr,D.ks,D.il.symm,D.jl.symm,D.lr,D.ls,D.ij,
    D.ir,D.is',D.jr,D.js,D.rs,D.left,D.cut,D.right⟩

theorem Layout.second (D : Layout A i j k l r s) : Layout A i j l k r s := D.swap.flip.swap

theorem Arms.empty (H : Arms A s r o) (E : C A 4=18) (D : Layout A i j k l r s)
    (x : Xij A i j=4) (y : Xij A k l=4) : sum3 (edge A r i k)=0 := by
  rw [edge_sum A ⟨D.ir.symm,D.kr.symm,D.ik⟩,H.unique D.cut D.jk.symm]
  by_cases t : count A r i k=0
  · rw [t]
  have q : 0<count A i r k := by unfold count; rw [cube12]; change 0<count A r i k; omega
  have w : 0<count A k r i := by unfold count; rw [cube13]; exact q
  have m := H.five ⟨D.ir,D.ik,D.kr.symm⟩ q
  obtain ⟨v,g⟩ := Harrier.thin H.toHub m (H.force E D.swap x w)
  have := H.force E D y q v
  omega

theorem no_peak (H : Peak A s o) (E : C A 4=18) : False := by
  obtain ⟨r,P⟩ := H.arms (H.spoke_pos E)
  obtain ⟨i,ir,is',_⟩ := outside r s r s
  obtain ⟨j,k,l,D,x,y⟩ := P.layout ir is'
  have u := D.rotate.sum P
  have x' : Xij A j i=4 := (Xij_symm A j i).trans x
  have y' : Xij A l k=4 := (Xij_symm A l k).trans y
  rw [P.tight E,x,y,P.empty E D x y,P.empty E D.second x y',
    P.empty E D.flip x' y,P.empty E D.flip.second x' y',scale,ite_eq_left rfl,ite_eq_right P.rs] at u
  omega

theorem depth (h : Double A) : Skylark.W A+22≤10*A.length := by
  obtain ⟨b,q⟩ := Petrel.global_depth h
  by_cases p : Skylark.W A+21=10*A.length
  · obtain ⟨a,g,c,t,e⟩ := q.mp p
    obtain ⟨s,u,v⟩ := star h a g
    obtain ⟨o,H⟩ := getHub h a g u v
    exact (no_peak (A:=A) (s:=s) (o:=o) ⟨H,c,t⟩ e).elim
  omega

end Ternary.Dipper
