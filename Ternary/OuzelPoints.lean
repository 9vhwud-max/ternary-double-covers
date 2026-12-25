import Ternary.OuzelMatch

/-! Two points, twelve pairs and twenty triples force at least 26 four-sets with multiplicity. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Harrier

theorem matched (H : Core A) (p : 0<Xij A i j) :
    Xij A i j=4 ∧ ∀ k, k≠j → Xij A i k=0 := by
  obtain ⟨k,_,t,q⟩ := H.mate i
  by_cases e : j=k
  · subst k; exact ⟨t,q⟩
  have := q j e; omega

theorem apart (H : Core A) (p : Xij A i j=4) (t : Xij A r s=4) (ir : i≠r) (is' : i≠s) :
    j≠r ∧ j≠s := by
  have q : 0<Xij A s r := by rw [Xij_symm,t]; decide
  constructor
  · intro e; subst j
    rw [Xij_symm,(matched H (i:=r) (j:=s) (by omega)).2 i is'] at p
    omega
  · intro e; subst j
    rw [Xij_symm,(matched H q).2 i ir] at p; omega

theorem frame_two (H : Core A) (c : C A 2=12) :
    ∃ i j k l r s, Frame A i j k l r s ∧ Xij A r s=4 := by
  let r : Fin 6 := 0
  obtain ⟨s,rs,z,_⟩ := H.mate r
  obtain ⟨i,ir,is',_⟩ := Dipper.outside r s r s
  obtain ⟨j,ij,x,_⟩ := H.mate i
  obtain ⟨jr,js⟩ := apart H x z ir is'
  obtain ⟨k,kr,ks,ki,kj⟩ := Dipper.outside r s i j
  obtain ⟨l,kl,y,_⟩ := H.mate k
  obtain ⟨lr,ls⟩ := apart H y z kr ks
  obtain ⟨li,lj⟩ := apart H y x ki kj
  have D : Dipper.Layout A i j k l r s :=
    ⟨ij,ki.symm,li.symm,ir,is',kj.symm,lj.symm,jr,js,kl,kr,ks,lr,ls,rs,
      by omega,by omega,by omega⟩
  exact ⟨i,j,k,l,r,s,⟨D,x,y,fun u _ => H.blank u,Or.inr ⟨H.a,H.b,c,H.blank s,z⟩⟩,z⟩

theorem letters_two (H : Core A) (x : Xij A i j=4) (v : Z) : Y A i j v≤3 := by
  rw [←H.only x v]; have := H.letters i v; omega

theorem two (h : Double A) (a : C A 0=2) (b : C A 1=0) (c : C A 2=12)
    (t : C A 3=20) : 26≤C A 4 := by
  have H := core (by decide : 3≤6) h a b c (by rw [t]; decide)
  obtain ⟨i,j,k,l,r,s,D,z⟩ := frame_two H c
  have f := @empty_five 6 A (by decide) h a b c (by rw [t]; decide)
  have B : Seed A := ⟨h,t,two_points h a b,fun u => Or.inl (H.blank u),
    fun {_ _ k} p e => (matched H p).2 k e,f⟩
  have Q : Soft A := by
    intro i l _ _ g
    have := (matched H (show 0<Xij A i l by omega)).1
    exact False.elim (by omega)
  exact D.reserve B (D.early B (letters_two H D.x) (letters_two H D.y) (letters_two H z)) Q

end Ternary.Ouzel
