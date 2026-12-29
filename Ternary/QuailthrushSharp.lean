import Ternary.QuailthrushTriangle

/-! The one-dimensional triple needs the entire coefficient eight. -/
namespace Ternary.Quailthrush
open Lower Chart
set_option maxHeartbeats 4540000
set_option maxRecDepth 4546

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
def triangle : List (Box 1) :=
  [(.omitOne 0,()),(.omitOne 1,()),(.omitOne 2,())]

theorem triangle_cover : Double triangle := by
  intro p
  obtain ⟨i,p⟩ := p
  cases p
  revert i
  decide +kernel

theorem triangle_edges : CometInd.edges triangle=3 := by
  have a (i j : Fin 3) :
      adj (d:=1) (.omitOne i,()) (.omitOne j,())=1 := by
    have t : key (n:=1) (.omitOne i,())=key (n:=1) (.omitOne j,()) := rfl
    simp [adj,clique t]
  change (adj (d:=1) (.omitOne 0,()) (.omitOne 1,())+
    (adj (d:=1) (.omitOne 0,()) (.omitOne 2,())+0))+
    ((adj (d:=1) (.omitOne 1,()) (.omitOne 2,())+0)+(0+0))=3
  rw [a,a,a]

theorem necessary_eight (c : Nat)
    (v : 756*CometCore.weight triangle ≤
      2^1*(326*triangle.length+170*CometInd.edges triangle+c*triangle.length)) : 8≤c := by
  rw [CometCore.full triangle_cover,triangle_edges,show triangle.length=3 by rfl] at v
  omega

end Ternary.Quailthrush
