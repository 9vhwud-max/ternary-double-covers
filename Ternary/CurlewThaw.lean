import Ternary.CurlewSave

/-! A low-price ray limits the other spokes to two boxes. -/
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
theorem Lock.frozen {ltr : Z} (F : Lock A s) (u : i≠s) (x : Xij A s i=2)
    (P : Pins A i) (h : w≠v) (k : ltr≠v) (m : w≠ltr)
    (W : Post A i s w) (U : Post A i s ltr)
    (z : rows A i v≤10) : spoke A s≤4 := by
  have frozen' (j) (ij : i≠j) : edge A i s j v=Xij A s j :=
    Curlew.frozen u h k m W U j ij
  have cap (j : Fin 5) : Xij (restrictList A i v) (drop i s) j≤2 := by
    obtain ⟨t,it,r⟩ := lift_axis i j
    subst j
    change edge A i s t v≤2
    rw [frozen' t it]
    by_cases g : t=s
    · subst t; rw [diag]; decide
    have := F.ray g; omega
  have a := P.all u (by rw [Xij_symm,x,F.root]) v
  have t := saved (restrict_double F.base.double i v) (P.point v) (P.three v)
    ((line A u v).trans a) cap
  unfold rows at z
  by_cases e : ∃ j, i≠j ∧ Xij A s j≠0
  · obtain ⟨j,ij,p⟩ := e
    have z' (l) (li : l≠i) (lj : l≠j) : Xij A s l=0 := by
      have y := sum_two_le (Xij (restrictList A i v) (drop i s)) (apart li.symm ij lj)
      change edge A i s l v+edge A i s j v≤spoke (restrictList A i v) (drop i s) at y
      rw [frozen' _ li.symm,frozen' _ ij] at y
      have js : j≠s := by intro r; subst j; exact p (diag _ _)
      have := F.ray js; omega
    have r : spoke A s=Xij A s i+Xij A s j := two_terms ij z'
    have js : j≠s := by intro r; subst j; exact p (diag _ _)
    have := F.ray js; omega
  have z' (j) (ji : j≠i) : Xij A s j=0 :=
    Classical.byContradiction fun p => e ⟨j,ji.symm,p⟩
  rw [spoke_of A z',x]; decide

end Ternary.Curlew
