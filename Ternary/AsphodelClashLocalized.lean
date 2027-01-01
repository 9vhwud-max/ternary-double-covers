import Ternary.AsphodelClashThree

/-! An obstruction with all four-coordinate bills replaced by source slices. -/
namespace Ternary.AsphodelClash
open Cycle Lift
set_option maxHeartbeats 15620000
set_option maxRecDepth 15626

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
open AsphodelMove
open AsphodelLift
/-- The indices of the two columns are fixed throughout, irrespective of which
    one is the opening supplied by a row. -/
theorem localized (h : Double L) (sz : b∈units L z)
    (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (bm : b∈units L (child z m x))
    (ki : Ray L (child z k t) z i k) (kj : Ray L (child z k t) z j k)
    (li : Ray L (child z l u) z i l) (lj : Ray L (child z l u) z j l)
    (mi : Ray L (child z m x) z i m) (mj : Ray L (child z m x) z j m)
    (kl : blemish L k l z=0) (km : blemish L k m z=0) (lm : blemish L l m z=0)
    (ki0 : dirty L i k l z=0) (ki1 : dirty L i k m z=0) (li0 : dirty L i l m z=0)
    (kj0 : dirty L j k l z=0) (kj1 : dirty L j k m z=0) (lj0 : dirty L j l m z=0) :
    1 ≤ blemish L i j (child z k t) + blemish L i j (child z l u) +
        blemish L i j (child z m x) + strike L z i j k l t u +
        strike L z i j k m t x + strike L z i j l m u x := by
  apply Nat.le_of_not_gt
  intro v0
  exact trapped h sz bk bl bm (direct h ki kj (by omega))
    (direct h li lj (by omega)) (direct h mi mj (by omega))
    ⟨kl,ki0,kj0,by omega⟩ ⟨km,ki1,kj1,by omega⟩ ⟨lm,li0,lj0,by omega⟩

end Ternary.AsphodelClash
