import Ternary.ElepaioNet

/-! Two guarded and paid shortages force the second trace bit simultaneously. -/
namespace Ternary.Elepaio
open Lower Chart
set_option maxHeartbeats 3250000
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
theorem bit_one {x : Window d} (p : Paid A M x)
    (a : Active.count A x=0) (m : Active.count M x=0) : CometCore.bit A x=1 := by
  unfold Paid NovaCover.mark at p
  rw [ite_eq_left a,m] at p
  unfold CometCore.bit at p ⊢
  omega

/-- A hole with the required second trace bit, not just a numerical shortage. -/
structure Signal (A M : List (Box d)) (X : Path (Fin d)) (x : Window d) : Prop where
  agrees : Along X x
  letters : ¬External X x
  bare : Active.count A x=0
  hole : Active.count M x=0
  odd : CometCore.bit A x=1

theorem signal (h : Short M X) (a : mass id A X=0) (g : Matched A M X)
    {x : Window d} (s : Along X x) (w : Active.count M x=0) : Signal A M X x := by
  have y := zero_marks a s
  exact ⟨s,fun e => by have := h.2.1 x s (.inr e);omega,y,w,bit_one (g _ s) y w⟩

theorem paired (b : Aligned X Y)
    (h : Short M X) (a : mass id A X=0) (g : Matched A M X)
    (t : Short N Y) (c : mass id B Y=0) (m : Matched B N Y) :
    ∃ x y, Signal A M X x ∧ Signal B N Y y ∧ Coincide X x y := by
  obtain ⟨x,y,e,u,r,z,v⟩ := Treepie.common b h t
  exact ⟨x,y,signal h a g e z,signal t c m u v,r⟩

end Ternary.Elepaio
