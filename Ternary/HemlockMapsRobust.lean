import Ternary.HemlockMapsCharge

/-! Avoiding arbitrary additional tests after charging the patterns. -/
namespace Ternary.HemlockMaps
open Cycle Lift
set_option maxHeartbeats 13450000
set_option maxRecDepth 13456

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
variable {U V : Band n → Prop} {J : Band n → Band n} {φ : Band n → Bool}
open HemlockCount (size)
open HemlockDegree (arena Act Active stop)
open HemlockLight (drop)
variable {z : Win n}
open HemlockFlow (scalar)
open HemlockWing (Inside Relations)
open HemlockClock (Live)
open HemlockSpan (Outputs Additive Blanked)
open HemlockVisual (Dual)
open HemlockRegion (night day)
open HemlockFlow (product)
open TernShift (Visible)
open HemlockOrth (every uniform)
open HemlockSigned (Bright)
open TraceLine (Even)
open TraceShell (grid grow)
variable {X Y : IbisRegion.Set n} {b : Box n} {R : List (Pt n)}
open HemlockFare (fixed)
open HemlockWidth (single profile flag mask top)
variable {j : Nat} {s : Side}
open HemlockSignal (Starred)
open HemlockDawn (Layer)
open HemlockTeller (census)
theorem robust (h : Double L) (t : L.length<2^n)
    (a : 2*B.length<2*(2^n+patterns L)+extra L) :
    ∃ G w, Deep 2 G ∧ diff (uniform n) G w=true ∧ Null B (diff (uniform n) G) ∧
      ∀ z, diff (uniform n) G z=true → Dark L z := by
  have v := force h t
  unfold night at v
  let U := restrict (Closed (uniform n)) (lit L)
  have p : Linear U := HemlockLeaf.restrictLinear (U:=Closed (uniform n))
    (HemlockTrack.linear (uniform n)) (lit L)
  obtain ⟨A,r,_,e⟩ := HemlockCount.exactSize U
  obtain ⟨C,c,_,q⟩ := HemlockFixed.trim (U:=U) p r B
  change A.length=size (restrict (Closed (uniform n)) (lit L)) at e
  cases C with
  | nil => rw [List.length_nil] at q; omega
  | cons w C =>
    obtain ⟨⟨F,⟨m,l⟩,f,_⟩,_⟩ := c
    obtain ⟨G,j,k⟩ := HemlockProject.exact (D:=uniform n) h m
    rw [←j] at l f
    refine ⟨G,w,k,f,l,?_⟩
    intro z s
    rw [j] at s
    exact HemlockTheta.supported (D:=uniform n) (B:=[]) (F:=F)
      ⟨m.1,m.2,by intro _ i; cases i⟩ s

end Ternary.HemlockMaps
