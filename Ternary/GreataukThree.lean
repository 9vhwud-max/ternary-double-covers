import Ternary.GreataukPatch

/-! An actual crossing set in a hot assignment exhibits three different symbols on one axis. -/
namespace Ternary.Greatauk
open Lower Chart
set_option maxHeartbeats 3320000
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
def Three (Z : Window d → Prop) (i : Fin d) :=
  ∃ x y z, Z x ∧ Z y ∧ Z z ∧ axis x i≠axis y i ∧ axis x i≠axis z i ∧ axis y i≠axis z i

theorem wide {Z : Window d → Prop} (h : ¬Narrow Z i) : Three Z i := by
  obtain ⟨x,a⟩ : ∃ x, Z x := Classical.byContradiction
    (fun u => h ⟨none,none,fun w v => (u ⟨w,v⟩).elim⟩)
  obtain ⟨y,b,e⟩ : ∃ y, Z y ∧ axis x i≠axis y i := by
    apply Classical.byContradiction
    intro m
    exact h ⟨axis x i,none,fun w t =>
      .inl (Classical.byContradiction (fun u => m ⟨w,t,Ne.symm u⟩))⟩
  obtain ⟨z,c,u,v⟩ : ∃ z, Z z ∧ axis x i≠axis z i ∧ axis y i≠axis z i := by
    apply Classical.byContradiction
    intro m
    refine h ⟨axis x i,axis y i,fun w t => ?_⟩
    by_cases q : axis w i=axis x i
    · exact .inl q
    exact .inr (Classical.byContradiction (fun u => m ⟨w,t,Ne.symm q,Ne.symm u⟩))
  exact ⟨x,y,z,a,b,c,e,u,v⟩

def Trouble (A M : List (Box d)) (X : Path (Fin d)) (x : Window d) :=
  Along X x ∧ External X x ∧ Crossed A M X x

theorem free_three (h : Three (Trouble A M X) i) : Free X i := by
  obtain ⟨x,y,_,a,b,_,k,_⟩ := h
  intro e
  obtain ⟨⟨j,u⟩,m,p⟩ := List.mem_map.mp e
  change j=i at p
  subst i
  exact k ((a.1 _ m).trans (b.1 _ m).symm)

theorem obstruction (r : Bullfinch.Stress A M) (s : Valid X) (b : X≠[]) (t : Hot A M X) :
    ∃ i, Free X i ∧ Three (Trouble A M X) i := by
  apply Classical.byContradiction
  intro m
  have a (i) : Narrow (Trouble A M X) i := by
    apply Classical.byContradiction
    intro g
    exact m ⟨i,free_three (wide g),wide g⟩
  obtain ⟨v,w⟩ := patch a
  obtain ⟨x,y,h,c,k⟩ := strain r s b t v
  have := w x ⟨y,h,c⟩
  omega

end Ternary.Greatauk
