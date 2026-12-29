import Ternary.MonkbirdEscape

/-! Two distinct unassigned targets of genuine, unmarked pressure arrows. -/
namespace Ternary.Monkbird
open Lower Chart
set_option maxHeartbeats 3340000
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
/-- Only arrows actually witnessed where both lists have zero marks. -/
def Arrow (A M : List (Box d)) (i k : Fin d) :=
  k≠i ∧ ∃ w, Weka.Pressure A i w ∧ Active.count M w=0 ∧ axis w k=none

theorem ordinary {k : Fin d} (a : Arrow A M i k) : Weka.Spoke A i k := by
  obtain ⟨e,w,p,_,v⟩ := a
  exact ⟨e,w,p,v⟩

theorem mixed {k : Fin d} (p : FlareCut.Balanced A) (a : Arrow A M i k) : Solo A k :=
  joint_solo (Weka.to_joint p (ordinary a))

def Reached (A M : List (Box d)) (X : Path (Fin d)) (k : Fin d) :=
  Free X k ∧ ∃ i, (i,none)∈X ∧ Arrow A M i k

theorem reach {k : Fin d} {w : Window d} (h : Trouble A M X w)
    (b : Free X k) (e : axis w k=none) : Reached A M X k := by
  obtain ⟨i,m,t⟩ := Cattleegret.witness _ _ _ h.2.2.2.2
  have y := starts X i m
  exact ⟨b,i,y,fun g => b (List.mem_map.mpr ⟨_,y,g.symm⟩),w,t,h.2.2.2.1,e⟩

theorem other (r : Bullfinch.Stress A M) (c : Crown A M X) (b : Free X i) :
    ∃ k, k≠i ∧ Reached A M X k := by
  obtain ⟨w,t,h⟩ := escapes r c b
  obtain ⟨k,f,z⟩ := t.2.1
  exact ⟨k,by intro v;subst k;contradiction,reach t f z⟩

theorem two_targets (r : Bullfinch.Stress A M) (c : Crown A M X) :
    ∃ k l, k≠l ∧ Reached A M X k ∧ Reached A M X l := by
  have := room c.hot
  obtain ⟨i,b⟩ := can_grow (X:=X) (by omega)
  obtain ⟨l,_,t⟩ := other r c b
  obtain ⟨k,h,v⟩ := other r c t.1
  exact ⟨k,l,h,v,t⟩

end Ternary.Monkbird
