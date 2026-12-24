import Ternary.HarrierSquare

/-! Labelling the three matched edges from any loose triple. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}

open Zinc
variable {i₀ j₀ k₀ l₀ r₀ t₀ : Fin 6}

structure Ring (A : List (Box 6)) (i j k l r t : Fin 6) : Prop where
  ij : i≠j
  ik : i≠k
  il : i≠l
  ir : i≠r
  it : i≠t
  jk : j≠k
  jl : j≠l
  jr : j≠r
  jt : j≠t
  kl : k≠l
  kr : k≠r
  kt : k≠t
  lr : l≠r
  lt : l≠t
  rt : r≠t
  centre : Xij A i j=4
  left : Xij A k l=4
  right : Xij A r t=4
  zero₁ : Xij A k r=0
  zero₂ : Xij A k t=0
  zero₃ : Xij A l r=0
  zero₄ : Xij A l t=0

theorem Core.other_edge (H : Core L) (a : Xij L i j=4) (b : k≠j) :
    Xij L i k=0 := by
  obtain ⟨l,_,_,q⟩ := H.mate i
  have u : j=l := by
    by_cases s : j=l
    · exact s
    have := q j s; omega
  subst l; exact q _ b

theorem Core.ring (H : Core A) (D : Loose A i₀ k₀ r₀) :
    ∃ j l t, Ring A i₀ j k₀ l r₀ t := by
  obtain ⟨j,ij,m,_⟩ := H.mate i₀
  obtain ⟨l,kl,p,_⟩ := H.mate k₀
  obtain ⟨t,rt,q,_⟩ := H.mate r₀
  have mr := (Xij_symm A j i₀).trans m
  have pr := (Xij_symm A l k₀).trans p
  have qr := (Xij_symm A t r₀).trans q
  have w := H.other_edge mr D.ij.symm
  have y := H.other_edge mr D.ik.symm
  have z := H.other_edge pr D.jk.symm
  have a := D.a; have b := D.b; have c := D.c
  have a' := (Xij_symm A k₀ i₀).trans a
  have b' := (Xij_symm A r₀ i₀).trans b
  have c' := (Xij_symm A r₀ k₀).trans c
  have al {h o u : Fin 6} (v : Xij A h o=0) (f : Xij A u o=4) : h≠u := by
    intro e; subst h; omega
  have kt := al c qr
  have lt := al z qr
  exact ⟨j,l,t,ij,D.ij,al a pr,D.ik,al b qr,(al a' mr).symm,al w pr,
    (al b' mr).symm,al y qr,kl,D.jk,kt,(al c' pr).symm,lt,rt,m,p,q,c,
    H.other_edge p lt.symm,z,H.other_edge pr kt.symm⟩

structure Reading (m p q u r s t : Nat) : Prop where
  mass : m=p+q+u+r+s+t
  unit : p≠1 ∧ q≠1
  heavy :
    (3≤p ∨ 3≤u ∨ 3≤r) ∧
    (3≤p ∨ 3≤s ∨ 3≤t) ∧
    (3≤q ∨ 3≤u ∨ 3≤s) ∧
    (3≤q ∨ 3≤r ∨ 3≤t)

theorem FiveAxes.reading {a c x y z : Fin 5} (D : FiveAxes a c x y z)
    (h : Double B) (m : C B 0≤2) (n : C B 1≤3)
    (s : ∀ j, Xij B a j=0) (b : ∀ j, j≠a → Xi B j=0) :
    Reading (C B 2) (Xij B c x) (Xij B y z) (Xij B c y) (Xij B c z) (Xij B x y) (Xij B x z) :=
  ⟨D.mass B s,
    ⟨no_one h m (b _ D.ac.symm) (b _ D.ax.symm) D.cx,
      no_one h m (b _ D.ay.symm) (b _ D.az.symm) D.yz⟩,D.signal h m n s b⟩

end Ternary.Harrier
