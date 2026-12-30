import Ternary.SpecklewingWash

/-! A single interior site with four incidences can defeat the boundary obstruction. -/
namespace Ternary.Specklewing
open Lower Chart
set_option maxHeartbeats 5750000
set_option maxRecDepth 5756

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap

def words : List (Ink × Ink × Ink × Ink) :=
  [(0,1,0,2),(0,1,2,0),(1,1,1,2),(1,1,2,1),
   (2,0,0,2),(2,0,2,0),(2,2,0,1),(2,2,1,0)]

def freq4 (u w x y : Ink) :=
  (words.filter fun t => t.1 != u && t.2.1 != w && t.2.2.1 != x && t.2.2.2 != y).length

theorem interior :
    (∀ a b c e : Ink, freq4 a b c e =
      (if a=1 ∧ b=2 ∧ c=1 ∧ e=1 then 4 else if freq4 a b c e=0 then 0 else 2)) ∧
    (∀ b c : Ink, freq4 1 b c 0 = (if c=0 then 0 else 2) ∧
                     freq4 1 b 0 c = (if c=0 then 0 else 2)) := by
  decide

end Ternary.Specklewing
