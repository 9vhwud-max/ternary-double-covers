import Ternary.StiltsLinear

/-! Pressure survives in both directions along every other cut, and gives the digit increment. -/
namespace Ternary.Wheatears
open Lower Chart
set_option maxHeartbeats 3280000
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
theorem restrict_pressure {x : Window d}
    (p : Weka.Pressure L (old j i) (extendAt x j u)) :
    Weka.Pressure (takeCut L j u) i x := by
  obtain ⟨a,z,w,e,b,t⟩ := p
  rw [old_window] at a
  rw [count_cut] at z
  have r (v : Cut) : ∃ y, w v=extendAt y j u := by
    obtain ⟨y,h⟩ := peel (w v) j
    rw [b v j (Ne.symm (old_ne _ _)),at_new] at h
    exact ⟨y,h⟩
  let y := fun v => Classical.choose (r v)
  have g (v : Cut) : w v=extendAt (y v) j u := Classical.choose_spec (r v)
  refine ⟨a,z,y,?_,?_,?_⟩
  · intro v
    have m := e v
    rw [g,old_window] at m
    exact m
  · intro v k h
    have m := b v (old j k) (fun l => h (old_inj j _ _ l))
    rw [g,old_window,old_window] at m
    exact m
  simp only [g,count_cut] at t
  exact t

theorem old_pressure {x : Window d} :
    Weka.Pressure L (old j i) (extendAt x j u) ↔
    Weka.Pressure (takeCut L j u) i x :=
  ⟨restrict_pressure,Weka.upwards⟩

theorem project (x : Window d) (J : List (Fin d)) (L : List (Box (d+1)))
    (j : Fin (d+1)) (u : Cut) :
    hits L (J.map (old j)) (extendAt x j u)=hits (takeCut L j u) J x := by
  unfold hits
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [List.map_cons,total_cons,total_cons,ih,propext old_pressure]

theorem digit (p : FlareCut.Balanced L) {x : Window d}
    (z : Active.count L (extendAt x j none)=0) :
    CometCore.bit L (extendAt x j none)=
    (unit (Weka.Pressure L j (extendAt x j none))+CometCore.bit (singles L j) x)%2 := by
  rw [count_cut] at z
  change Active.count (singles L j) x=0 at z
  have e : unit (Weka.Pressure L j (extendAt x j none))=flow L j x%2 := by
    by_cases b : flow L j x%2=1
    · rw [yes ((Weka.exact_test p x j).mpr ⟨z,b⟩),b]
    rw [no (fun h => b ((Weka.exact_test p x j).mp h).2)]
    omega
  rw [e]
  change CometCore.bit L (KiteFace.star j x)=_
  unfold CometCore.bit
  rw [LimeFree.singleTrace]
  unfold Fernbird.flow Fernbird.column
  omega

end Ternary.Wheatears
