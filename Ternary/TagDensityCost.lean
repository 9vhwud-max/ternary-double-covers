import Ternary.TagDensityWitness

/-! Conflicting isolated tags force aggregate cancellation below the five-quarter threshold. -/
namespace Ternary.TagDensity
open Cycle Lift
set_option maxHeartbeats 7750000
set_option maxRecDepth 7756

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}
open TagWords (Flat Fixed Common)
open TagProfile (Reads)

theorem reads {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (t : Block (projection L i k) c e) (r : a≠c) :
    Reads L i j a b k := by
  intro z
  by_cases q : z=e
  · rw [q]
    exact first (Birchjay.sync (h i k) t) r
  exact second h s t r q

theorem separates {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (t : Block (projection L i k) c e) (r : a≠c) :
    Separates L i j a b :=
  TagProfile.distinct h s (reads h s t r)

theorem neutral {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (t : Block (projection L i k) c e) (r : a≠c)
    (p : i≠j) (v : Double L) (n : 4*L.length<5*2^d) :
    Reedfin.Vanishes L i j :=
  (TagProfile.bound (r:=2) h s (reads h s t r) v p).resolve_right (Nat.not_le_of_gt n)

end Ternary.TagDensity
