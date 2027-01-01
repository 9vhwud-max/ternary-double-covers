import Ternary.AsphodelMarksAnchor

/-! Three rows retaining one owner have at most six times the tolerance in common. -/
namespace Ternary.AsphodelMarks
open Cycle Lift
set_option maxHeartbeats 15800000
set_option maxRecDepth 15806

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
theorem width (h : Double L) (R q : Nat) (t : Ink) (z : Window d) (b : Box d)
    (k l m : Fin d) :
    sumI (fun i => test (Common L R q t z b k l m i)) ≤ 6*q := by
  by_cases e : ∃ i, Common L R q t z b k l m i
  · obtain ⟨i,p⟩ := e
    exact width_from h p
  have r (i : Fin d) : test (Common L R q t z b k l m i)=0 := no (fun g => e ⟨i,g⟩)
  simp only [r,sumI_zero,Nat.zero_le]

end Ternary.AsphodelMarks
