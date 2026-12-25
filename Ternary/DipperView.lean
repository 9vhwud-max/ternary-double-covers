import Ternary.DipperEdges

/-! Counting the old and new edges in each cut of a fixed arm. -/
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

open Zinc
variable {i₀ j₀ k₀ l₀ r₀ t₀ : Fin 6}

structure View (B : List (Box 5)) (a c x y z : Fin 5) (p q u b f g : Nat)
    (L M N T : Nat) : Prop extends FiveAxes a c x y z where
  alone : ∀ j, Xij B a j=0
  p₀ : Xij B c x=p
  q₀ : Xij B y z=q
  u₀ : Xij B c y=u
  b₀ : Xij B c z=b
  f₀ : Xij B x y=f
  g₀ : Xij B x z=g
  colC : Xi B c=L
  colX : Xi B x=M
  colY : Xi B y=N
  colZ : Xi B z=T

theorem Layout.view (D : Layout A i₀ j₀ k₀ l₀ r₀ t₀) (H : Arms A s r o) (v : Z) :
    ∃ a c x y z, View (restrictList A i₀ v) a c x y z
      (edge A i₀ k₀ l₀ v) (edge A i₀ r₀ t₀ v) (edge A i₀ k₀ r₀ v)
      (edge A i₀ k₀ t₀ v) (edge A i₀ l₀ r₀ v) (edge A i₀ l₀ t₀ v)
      (Y A i₀ k₀ v) (Y A i₀ l₀ v) (Y A i₀ r₀ v) (Y A i₀ t₀ v) := by
  obtain ⟨a,Ja⟩ := keep i₀ j₀ D.ij
  obtain ⟨c,Kc⟩ := keep i₀ k₀ D.ik
  obtain ⟨x,Lx⟩ := keep i₀ l₀ D.il
  obtain ⟨y,Ry⟩ := keep i₀ r₀ D.ir
  obtain ⟨z,Tz⟩ := keep i₀ t₀ D.is'
  have F : FiveAxes a c x y z := ⟨separate Ja Kc D.jk,separate Ja Lx D.jl,
    separate Ja Ry D.jr,separate Ja Tz D.js,separate Kc Lx D.kl,separate Kc Ry D.kr,
    separate Kc Tz D.ks,separate Lx Ry D.lr,separate Lx Tz D.ls,separate Ry Tz D.rs⟩
  let B := restrictList A i₀ v
  have u : ∀ p, Xij B a p=0 := by
    intro p; unfold B
    rcases F.all p with e|e|e|e|e
    · simp [e,Xij]
    · rw [e,← edge_cut A ⟨D.ij,D.ik,D.jk⟩ Ja Kc]; exact H.alone D.cut ⟨D.ij,D.ik,D.jk⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.il,D.jl⟩ Ja Lx]; exact H.alone D.cut ⟨D.ij,D.il,D.jl⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.ir,D.jr⟩ Ja Ry]; exact H.alone D.cut ⟨D.ij,D.ir,D.jr⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.is',D.js⟩ Ja Tz]; exact H.alone D.cut ⟨D.ij,D.is',D.js⟩ v
  exact ⟨a,c,x,y,z,F,u,(edge_cut A ⟨D.ik,D.il,D.kl⟩ Kc Lx v).symm,
    (edge_cut A ⟨D.ir,D.is',D.rs⟩ Ry Tz v).symm,(edge_cut A ⟨D.ik,D.ir,D.kr⟩ Kc Ry v).symm,
    (edge_cut A ⟨D.ik,D.is',D.ks⟩ Kc Tz v).symm,(edge_cut A ⟨D.il,D.ir,D.lr⟩ Lx Ry v).symm,
    (edge_cut A ⟨D.il,D.is',D.ls⟩ Lx Tz v).symm,(Zinc.one_eq A v D.ik Kc).symm,
    (Zinc.one_eq A v D.il Lx).symm,(Zinc.one_eq A v D.ir Ry).symm,
    (Zinc.one_eq A v D.is' Tz).symm⟩

def row2 (A : List (Box 6)) := lineSum A (fun B => C B 2)

theorem Layout.sum (D : Layout A i₀ j₀ k₀ l₀ r₀ t₀) (H : Arms A s r o) :
    row2 A i₀ = Xij A k₀ l₀+Xij A r₀ t₀+sum3 (edge A i₀ k₀ r₀)+sum3 (edge A i₀ k₀ t₀)+
      sum3 (edge A i₀ l₀ r₀)+sum3 (edge A i₀ l₀ t₀) := by
  have g (v : Z) : C (restrictList A i₀ v) 2 = edge A i₀ k₀ l₀ v+edge A i₀ r₀ t₀ v+
      edge A i₀ k₀ r₀ v+edge A i₀ k₀ t₀ v+edge A i₀ l₀ r₀ v+edge A i₀ l₀ t₀ v := by
    obtain ⟨a,c,x,y,z,F⟩ := D.view H v
    rw [F.mass _ F.alone,F.p₀,F.q₀,F.u₀,F.b₀,F.f₀,F.g₀]
  have q := H.fixed ⟨D.ik,D.il,D.kl⟩ D.left
  have p := H.fixed ⟨D.ir,D.is',D.rs⟩ D.right
  have := g 0; have := g 1; have := g 2
  simp only [row2,lineSum,sum3] at q p ⊢
  omega

end Ternary.Dipper
