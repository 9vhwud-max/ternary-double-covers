import Ternary.CurlewDepth

/-! A blank of degree three cannot point to a blank of degree at most four. -/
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
theorem Ten.calls (T : Ten A) (z : Xi A i=0) (y : Xi A j=0) (ij : i≠j)
    (small : spoke A i≤1+Xij A i j) : shout A i j := by
  apply Classical.byContradiction; intro bad
  have q (v) : 3+Y A i j v≤col A i v := by
    have t := (empty T.double T.a z v).1
    have b : sources A i v=0 := by rw [Harrier.src]; exact t
    obtain ⟨k,_,h⟩ := Avocet.shout_at T.double b
    have kj : k≠j := by intro g; subst k; exact bad ⟨v,b,h⟩
    have w : Y A i k v+Y A i j v≤col A i v :=
      sum_two_le (fun k => Y A i k v) kj
    omega
  have e := Y_sum A i j ij
  have p : sum3 (col A i)+Xi A i=5+2*spoke A i := by
    rw [← T.b]; exact columns A i
  have := q 0; have := q 1; have := q 2
  unfold sum3 at e p; omega

theorem Ten.no_link (T : Ten A) (z : Xi A i=0) (y : Xi A j=0)
    (p : spoke A i=3) (q : spoke A j≤4) : Xij A i j=0 := by
  by_cases ij : i=j
  · subst i; exact diag _ _
  by_cases e : 2≤Xij A i j
  · have a := T.calls z y ij (by omega)
    have := shout_cost a y
    have b := T.calls y z (Ne.symm ij) (by rw [Xij_symm]; omega)
    have := shout_both T.double z y a b; have := sp A i j; omega
  have f (v) : Y A i j v=0 := by
    have := Y_cap A i j ij v
    have := Y_ne_one T.double T.a i z j v; omega
  have := Y_sum A i j ij; rw [sum3,f,f,f] at this; omega

theorem Ten.beam (T : Ten A) (F : Split A r s) (z : Xi A i=0)
    (f : ∀ j, Xi A j=0 → spoke A j≤4) :
    12≤3*spoke A i+Xij A r i+Xij A s i := by
  have := T.deep F z
  by_cases q : 4≤spoke A i
  · omega
  have g (j) (jr : j≠r) (js : j≠s) : Xij A i j=0 :=
    T.no_link z (F.blank _ jr.symm js.symm) (by omega) (f _ (F.blank _ jr.symm js.symm))
  have t : spoke A i=Xij A i r+Xij A i s := two_terms F.rs g
  rw [Xij_symm A i r,Xij_symm A i s] at t; omega

end Ternary.Curlew
