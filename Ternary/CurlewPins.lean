import Ternary.CurlewCaps

/-! When the three children have exactly three lines each. -/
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
structure Pins (A : List (Box 6)) (i : Fin 6) : Prop where
  double : Double A
  none : C A 0=0
  blank : Xi A i=0
  col3 : ∀ v, col A i v=3

theorem pins (h : Double A) (a : C A 0=0) (hi : Xi A i=0)
    (e : C A 1+2*spoke A i=9) : Pins A i := by
  have u := columns A i
  have := (empty h a hi 0).2.1
  have := (empty h a hi 1).2.1
  have := (empty h a hi 2).2.1
  change sum3 (col A i)+Xi A i=_ at u
  unfold sum3 at u
  refine ⟨h,a,hi,fun v => ?_⟩
  rcases three v with rfl|rfl|rfl <;> omega

theorem Pins.point (P : Pins A i) (v : Z) :
    C (restrictList A i v) 0=0 := (empty P.double P.none P.blank v).1

theorem Pins.three (P : Pins A i) (v : Z) :
    C (restrictList A i v) 1=3 := (sumY A i v).symm.trans (P.col3 v)

theorem Pins.column (P : Pins A i) (ir : i≠r) (v : Z) :
    Y A i r v=0 ∨ Y A i r v=3 := by
  obtain ⟨c,t,g⟩ := star (restrict_double P.double i v) (P.point v) (P.three v)
  rw [← line A ir]
  by_cases u : drop i r=c
  · exact .inr (u ▸ t)
  exact .inl (g _ u)

theorem Pins.mod (P : Pins A i) (r : Fin 6) :
    (Xi A r+2*Xij A i r)%3=0 := by
  by_cases ir : i=r
  · subst r; rw [diag,P.blank]
  have y := Y_sum A i r ir
  have := P.column ir 0; have := P.column ir 1; have := P.column ir 2
  unfold sum3 at y; omega

theorem Pins.post (P : Pins A i) (ir : i≠r) (e : Y A i r v=3) (t : rows A i v=8) :
    Post A i r v :=
  light (restrict_double P.double i v) (P.point v) (P.three v) t ((line A ir v).trans e)

theorem Pins.all (P : Pins A i) (ir : i≠r) (e : Xi A r+2*Xij A i r=9) (v : Z) :
    Y A i r v=3 := by
  have y := Y_sum A i r ir
  have := P.column ir 0; have := P.column ir 1; have := P.column ir 2
  unfold sum3 at y
  rcases Sora.three v with rfl|rfl|rfl <;> omega

theorem Pins.twice (P : Pins A i) (ir : i≠r) (e : Xi A r+2*Xij A i r=6) :
    ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧ Y A i r v=0 ∧ Y A i r w=3 ∧ Y A i r u=3 := by
  have y := Y_sum A i r ir
  have := P.column ir 0; have := P.column ir 1; have := P.column ir 2
  unfold sum3 at y
  by_cases t : Y A i r 0=0
  · exact ⟨0,1,2,by decide,by decide,by decide,by omega⟩
  by_cases t' : Y A i r 1=0
  · exact ⟨1,0,2,by decide,by decide,by decide,by omega⟩
  exact ⟨2,0,1,by decide,by decide,by decide,by omega⟩

end Ternary.Curlew
