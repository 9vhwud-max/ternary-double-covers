import Ternary.TernUnionRanks

/-! Signed repair by boxes and free line-even fields, with rank-priced exceptions. -/
namespace Ternary.TernDelete
open Cycle Lift
set_option maxHeartbeats 11650000
set_option maxRecDepth 11656

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
open TernLabel (pattern)
open TernOdd (ink minus neg)
variable {R : List (Box n)}
open TernEven (defect)
variable {F : Set n} {s : Bool} {Q : List (Box n)}
open TernUnion (correction)
def Fits (L M Q : List (Box n)) (s : Bool) (F Y : Set n) :=
  ∀ x, Y x=false → (defect L M s x ^^ F x)=shade Q x

theorem costBound (h : Double L) (p : L.Perm (M++R)) (e : Even F)
    (t : Fits L M Q s F Y) :
    2*2^n+correction L Q≤L.length+2*(Q.length+rank Y) := by
  have u := TernUnion.exception (Q:=Q) (Y:=Y) h (TernSign.cover h p s e) t
  omega

theorem readings (h : Double L) (p : L.Perm (M++R)) (e : Even F)
    (t : Fits L M Q s F Y) {A : List (Pt n)} (a : IbisRegion.Reads Y A) :
    2*2^n+correction L Q≤L.length+2*(Q.length+A.length) := by
  have u := costBound h p e t
  have v := IbisPrice.upper a
  omega

end Ternary.TernDelete
