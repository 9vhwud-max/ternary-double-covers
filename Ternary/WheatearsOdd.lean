import Ternary.WheatearsAccount

/-! The pressure sum is odd on every hole, and the mask holes determine the second bit. -/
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
theorem odd (s : Valid X) (p : FlareCut.Balanced A) (z : mass id A X=0)
    {w : Window d} (b : Signal A M X w) : hits A (stars X) w%2=1 :=
  (account s p z b.agrees).symm.trans b.odd

theorem vanishes (s : Valid X) (r : Weka.Guard A X) (z : mass id A X=0)
    {w : Window d} (t : Along X w) (a : External X w) : CometCore.bit A w=0 := by
  rw [account s r.even z t,←encode r.even z t (starts X)]
  exact dark r z t a (starts X)

theorem affine (r : Weka.Guard A X) (z : mass id A X=0)
    (h : Short M X) (g : Matched A M X) {J : List (Fin d)} (j : Within X J)
    (e : ∀ w, Signal A M X w → hits A J w%2=1) :
    ∀ w, Along X w → hits A J w%2=CometCore.bit A w := by
  intro w a
  rw [account h.1 r.even z a]
  exact linear r z h g j (starts X)
    (fun x b => (e x b).trans (odd h.1 r.even z b).symm) w a

theorem unique_digit (r : Weka.Guard A X) (z : mass id A X=0)
    (h : Short M X) (g : Matched A M X)
    (u : ∀ w, Along X w → External X w → bit B w=0)
    (e : ∀ w, Signal A M X w → bit B w=1) :
    ∀ w, Along X w → bit B w=CometCore.bit A w := by
  have v {x : Window d} (t : Along X x) :
      bit (mix A (stars X)) x=CometCore.bit A x :=
    (encode r.even z t (starts X)).trans (account h.1 r.even z t).symm
  intro w a
  rw [←v a]
  apply Tinkerbird.unique h _ _ w a
  · exact fun x t y => (u _ t y).trans (dark r z t y (starts X)).symm
  intro x t m
  have b := signal h z g t m
  rw [e _ b,v t,b.odd]

end Ternary.Wheatears
