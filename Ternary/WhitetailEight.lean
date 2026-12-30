import Ternary.WhitetailSources

/-! The deletion budget for eight axes in dimension twelve. -/
namespace Ternary.Whitetail
open Lower Chart
set_option maxHeartbeats 5660000
set_option maxRecDepth 5666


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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal

theorem cost_eight (p : Double A) (c : Assigned A D W E) (h : Source E J)
    (v : J.length=8) :
    let k := d-8
    247*4^k+30*3^k≤2^k*(A.length+2*D.length)+2*W.length ∧
    246*4^k+31*3^k≤2^k*(A.length+2*D.length)+W.length :=
  source_prices p c h v (by decide) (by decide)

theorem twelve (p : Double A) (y : d=12) (t : A.length≤2^d)
    (c : Assigned A D W E) (h : Source E J) (v : J.length=8) :
    63≤16*D.length+W.length := by
  subst d
  have b := (cost_eight p c h v).1
  change 65662≤16*(A.length+2*D.length)+2*W.length at b
  change A.length≤4096 at t
  omega

end Ternary.Whitetail
