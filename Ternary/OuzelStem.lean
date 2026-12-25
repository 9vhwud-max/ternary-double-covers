import Ternary.OuzelPoints

/-! At the stem, count on one end and parity on the other. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Hazel Ibis Harrier Myrtle Dipper

variable {o : Fin 6 → Z}

theorem stem_low (H : Arms A s r o) (v : Z) : 3≤Y A r s v := by
  have w : 0<Xij A r s := by rw [H.stem]; decide
  have p : C (restrictList A r v) 1=Y A r s v := by
    have a : s≠r := H.rs.symm
    rw [←sumY,two_terms a (fun k ks _ => H.blank w k ks ks v),y_self,Nat.add_zero]
  rw [←p]; exact (H.free_cut H.rs v).2.1

theorem stem_high (H : Arms A s r o) (v : Z) : Y A r s v≤3 := by
  obtain ⟨x,y,p,q,z⟩ := other v
  have t := Y_sum A r s H.rs
  rw [H.center,H.stem,perm3 _ p q z] at t
  have := stem_low H x
  have := stem_low H y
  omega

theorem old_three (H : Arms A s r o) (D : Dipper.Layout A i j k l r s)
    (p : Xij A i j=4) (v : Z) : Y A i j v≤3 := by
  have a : C (restrictList A i v) 1=Y A i j v+Y A i s v := by
    rw [←sumY,two_terms D.js (fun k kj ks => H.blank D.cut k kj ks v)]
  by_cases f : v=o i
  · subst v
    rw [Osprey.pin H D p,H.anchor i D.is' (H.unique D.cut D.js.symm),ite_eq_left rfl] at a
    omega
  rw [Osprey.off_anchor H D p v f] at a; omega

theorem soft_stem (H : Arms A s r o) (v : Z) : freqAt A (pair s r) s v≤2 := by
  have w : 0<Xij A s r := by rw [Xij_symm,H.stem]; decide
  have p : C (restrictList A s v) 1=Y A s r v := by
    rw [←sumY,two_terms H.rs (fun k kr ks => H.blank w k kr ks v),y_self,Nat.add_zero]
  have u := low_mod (restrict_double H.double s v)
  rw [H.centre v,p] at u
  have q := Y_cap A s r H.rs.symm v
  rw [H.rest r H.rs,Xij_symm A s r,H.stem] at q
  rw [←H.Y_pair H.rs.symm H.rs v]; omega

theorem star_soft (H : Arms A s r o) : Soft A := by
  intro i l _ e p v
  have ls : l≠s := by intro f; subst l; rw [H.center] at e; omega
  by_cases q : l=r
  · subst l
    have f : i=s := by
      by_cases u : i=s
      · exact u
      have w : 0<Xij A r s := by rw [H.stem]; decide
      rw [Xij_symm,H.unique w u] at p; omega
    subst i; exact soft_stem H v
  obtain ⟨j,_,_,_,x,u⟩ := H.pair l q ls
  rw [Xij_symm] at p
  by_cases f : i=j
  · rw [f] at p; omega
  rw [u i f] at p; omega

end Ternary.Ouzel
