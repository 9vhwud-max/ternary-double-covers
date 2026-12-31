import Ternary.MosslarkResolve

/-! Combine base reflection and vanishing terms in the same list. -/
namespace Ternary.Mosslark
open Cycle Lift
set_option maxHeartbeats 7440000
set_option maxRecDepth 7446

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay
open Reedfin
open Dawnjay (Local Edge sidePair)

theorem start {L : List (Box d)} (c : ∀ x, tally L x=k) (r : Flags d)
    (h : Ready (MatrixAt (fun b => b∈L)) r) :
    residue L k r=0 := by
  have t := Mistjay.reflection (transfer h) (fun _ z => z) c
  have w := (exact_iff L k (chart r)).mpr t
  rw [lookup] at w
  exact w

theorem full {L : List (Box d)} (a : Alternative L) (c : ∀ x, tally L x=k)
    (r : Flags d) : residue L k r=0 :=
  Lakejay.extend _ _ (start c) (freeze_pair k a) r

theorem identity {L : List (Box d)} (a : Alternative L) (c : ∀ x, tally L x=k)
    (r : Chart d) :
    charge L Query.hi (uniform d) r+charge L Query.lo (uniform d) r=
      2*k*level (uniform d) r :=
  (exact_iff L k r).mp (full a c (coord r))

end Ternary.Mosslark
