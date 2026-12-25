import Ternary.OspreyBalance

/-! The anchor has five lines, the other letters have three. Read the critical ranks eight and seven. -/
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

theorem off_anchor (H : Arms A s r o) (D : Layout A i j k l r s)
    (x : Xij A i j=4) (v : Z) (hv : v≠o i) : C (restrictList A i v) 1=3 := by
  obtain ⟨e,u,b,_⟩ := H.free_cut D.is' v
  have p : C (restrictList A i v) 1=Y A i j v+Y A i s v := by
    rw [←sumY]
    exact two_terms D.js (fun k kj ks => H.blank D.cut k kj ks v)
  have q := Y_cap A i j D.ij v
  rw [H.rest j D.js,x] at q
  rw [H.anchor i D.is' (H.unique D.cut D.js.symm) v,ite_eq_right hv] at p
  omega

theorem pin (H : Arms A s r o) (D : Layout A i j k l r s) (x : Xij A i j=4) :
    C (restrictList A i (o i)) 1=5 := by
  obtain ⟨v,w,t,u,z⟩ := other (o i)
  have a := H.lines_sum D.cut
  rw [x,H.rest i D.is',lineSum,perm3 _ t u z] at a
  have := off_anchor H D x v t; have := off_anchor H D x w u
  omega

theorem picture (H : Arms A s r o) (D : Layout A i j k l r s) (v : Z) :
    ∃ a c x y z, View (restrictList A i v) a c x y z
      (edge A i k l v) (edge A i r s v) (edge A i k r v) (edge A i k s v)
      (edge A i l r v) (edge A i l s v)
      0 0 0 (if v=o i then 3 else 0) := by
  obtain ⟨a,c,x,y,z,F⟩ := D.view H v
  rw [H.blank D.cut k D.jk.symm D.ks v,H.blank D.cut l D.jl.symm D.ls v,
    H.blank D.cut r D.jr.symm D.rs v,H.anchor i D.is' (H.unique D.cut D.js.symm)] at F
  exact ⟨a,c,x,y,z,F⟩

theorem read_eight (F : View B a c x y z P Q U T V J 0 0 0 0)
    (h : Double B) (m : C B 0=0) (n : C B 1=3) (w : C B 2=8) (q : Q≤3) :
    P=0 ∧ Q=0 ∧ ((U=4 ∧ T=0 ∧ V=0 ∧ J=4) ∨ (U=0 ∧ T=4 ∧ V=4 ∧ J=0)) := by
  obtain ⟨_,_,_,f,M⟩ := matching h m n w
  have t {r : Nat} {i j : Fin 5} (u : Xij B i j = r) : r=0 ∨ r=4 := by
    rw [M.2.2] at u; split at u <;> omega
  have e := F.high h m n rfl rfl rfl rfl
  have g := e.mass
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e.heavy
  have := t F.q₀; have := t F.u₀; have := t F.b₀; have := t F.f₀; have := t F.g₀
  omega

theorem read_seven (F : View B a c x y z P Q U 0 0 J 0 0 0 3)
    (h : Double B) (m : C B 0=0) (n : C B 1=5) (w : C B 2=7) (u : 2≤U) (j : 2≤J) :
    P=0 ∧ 3≤U ∧ 3≤J ∧ Q+U+J=7 := by
  have g := F.mass B F.alone
  rw [F.p₀,F.q₀,F.u₀,F.b₀,F.f₀,F.g₀] at g
  have r : 3≤U := by
    have t := no_tiny h m n w F.colC F.colY F.cy
    rw [F.u₀] at t; omega
  have p : P=0 := by
    have t := no_tiny h m n w F.colC F.colX F.cx
    have v := no_one h (by omega) F.colC F.colX F.cx
    rw [F.p₀] at t v; omega
  have b := sum_Xi B
  rw [F.sum,F.colC,F.colX,F.colY,F.colZ] at b
  have l : Xi B a=2 := by omega
  have price := Wren.row_price h x
  rw [F.sum] at price
  simp only [Wren.tariff,m,F.colX,F.ax.symm,F.cx.symm,F.xy,F.xz,
    ite_true,ite_false,
    Xij_symm B x a,Xij_symm B x c,F.alone,F.p₀,p,F.f₀,F.g₀,l,F.colC,F.colY,F.colZ] at price
  have g₀ : Wren.room 0 0 0 0=0 := by decide
  have g₂ : Wren.room 0 0 2 0=0 := by decide
  rw [g₀,g₂] at price
  unfold Wren.room at price
  split at price <;> omega

end Ternary.Osprey
