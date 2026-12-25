import Ternary.CurlewSplit

/-! At a unique centre the five blank taxes saturate the edge budget. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
structure Lock (A : List (Box 6)) (s : Fin 6) : Prop where
  base : Ten A
  root : Xi A s=5
  off : ∀ i, i≠s → Xi A i=0
  fee : ∀ i, i≠s → sumI (tax A i)=2
  eq : ∀ i j, Xij A i j=tax A i j+tax A j i

theorem Ten.lock (T : Ten A) (y : Xi A s=5) : Lock A s := by
  have z := Curlew.alone A (s:=s) (y.trans T.b.symm)
  let g i := 2*quiet A i
  have w (i) : quiet A i+(if i=s then 1 else 0)=1 := by
    by_cases t : i=s
    · simp [t,quiet,y]
    simp [t,quiet,z i t]
  have p := congrArg sumI (funext w)
  rw [sumI_add,sumI_delta,sumOne] at p
  have q (i) : g i≤sumI (tax A i) := by
    unfold g
    by_cases d : i=s
    · simp [quiet,d,y]
    have u := tax_row T.double (z i d)
    have := T.a; have := T.b
    rw [quiet,ite_eq_left (z i d)]; omega
  have e : C A 2≤sumI g := by
    unfold g; rw [sumI_mul,T.c]; omega
  obtain ⟨rows,eq⟩ := (fund A g (tax A) q (tax_pair T.double)).2 e
  refine ⟨T,y,z,?_,eq⟩
  intro i is'
  rw [rows]; simp [g,quiet,z i is']

theorem Lock.four (F : Lock A s) (u : i≠s) (w : j≠s) :
    Xij A i j=0 ∨ (Xij A i j=4 ∧ tax A i j=2) := by
  classical
  have q := F.eq i j
  have t : shout A i j → 3≤Xij A i j := fun p => shout_cost p (F.off _ w)
  have v : shout A j i → 3≤Xij A i j := by
    rw [Xij_symm]
    exact fun p => shout_cost p (F.off _ u)
  simp only [tax,F.off _ u,F.off _ w,ite_true] at q ⊢
  split at q <;> split at q <;> grind

theorem Lock.ray (F : Lock A s) (u : i≠s) :
    Xij A s i=0 ∨ (Xij A s i=2 ∧ spoke A i=2) := by
  have w : tax A i s=Xij A s i := by
    simp [tax,F.off _ u,F.root,Xij_symm A i s]
  have e := F.fee _ u
  by_cases h : Xij A s i=0
  · exact .inl h
  have q (j) (t : j≠s) : Xij A i j=0 := by
    have us := sum_two_le (tax A i) t
    have := F.four u t; omega
  have l := spoke_of A q
  rw [Xij_symm A i s] at l
  have r := (F.base.blank (F.off _ u)).1
  have a := sumI_ge (tax A i) s
  exact .inr (by omega)

end Ternary.Curlew
