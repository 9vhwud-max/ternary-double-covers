import Ternary.SunbitternTrigger

/-! Two incoming unmarked pressure arrows demand an edge leaving those three vertices. -/
namespace Ternary.Sunbittern
open Lower Chart
set_option maxHeartbeats 3350000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
open Monkbird
variable {k l : Fin d}
theorem incoming (p : FlareCut.Balanced A) (h : Monkbird.Arrow A M k i) :
    Rosella.Three (At (family id A) [(i,none)]) k := by
  have z := Weka.to_joint p (Monkbird.ordinary h)
  have a := (Songlark.arrows id A k i).mpr z
  rw [branch_at]
  intro v
  obtain ⟨b,t,e⟩ := a v
  obtain ⟨y,m⟩ := on_star.mp t
  exact ⟨b,⟨⟨y,by simp [Rosella.Test]⟩,(Rosella.star _).mpr m⟩,e⟩

theorem more (r : Bullfinch.Stress A M) (b : Solo A i) (h : Monkbird.Arrow A M k i)
    (a : Monkbird.Arrow A M l i) (e : k≠l) :
    ∃ v, v≠i ∧ v≠k ∧ v≠l ∧
      (Monkbird.Arrow A M i v ∨ Monkbird.Arrow A M k v ∨ Monkbird.Arrow A M l v) := by
  have f : Free [(i,none)] k := by simpa [Free] using (Ne.symm h.1)
  have g : Free [(i,none)] l := by simpa [Free] using (Ne.symm a.1)
  obtain ⟨x,y,w,z⟩ := outlet r (by simp [Valid]) f g e
    (incoming r.even h) (incoming r.even a) (hot_axis r b)
  obtain ⟨j,m,t⟩ := z.2.1
  obtain ⟨_,u,q,v⟩ := reach z m t
  have n : j≠l ∧ j≠k ∧ j≠i := by simpa [Free] using m
  refine ⟨j,n.2.2,n.2.1,n.1,?_⟩
  have c : u=l ∨ u=k ∨ u=i := by
    have d := List.mem_map_of_mem (f:=Prod.fst) q
    simpa using d
  rcases c with rfl|rfl|rfl
  · exact .inr (.inr v)
  · exact .inr (.inl v)
  exact .inl v

end Ternary.Sunbittern
