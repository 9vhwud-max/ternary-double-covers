import Ternary.IberisDriftTwo

/-! Add the centered energies of all marked occurrences at a window. -/
namespace Ternary.IberisEnergy
open Cycle Lift
set_option maxHeartbeats 18790000
set_option maxRecDepth 18796

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
open IberisDrift
def atSite (x : Window n) (B : Box n) := seen true x B*energy true B x

def pooled (A : List (Box n)) (x : Window n) := total A (atSite x)

theorem sum (A : List (Box n)) :
    census 1 1 (pooled A)=total A (fun B => census 1 1 (fun x => atSite x B)) :=
  census_total 1 1 A atSite

end Ternary.IberisEnergy
