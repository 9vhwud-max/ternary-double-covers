import Ternary.PrimroseEdgeFull

/-! Characterize the two incidence profiles at the last threshold. -/
namespace Ternary.PrimroseEdge
open Cycle Lift
set_option maxHeartbeats 23570000
set_option maxRecDepth 23576

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
open PrimroseRead
open PrimroseIndex
open PrimroseSelect
open PrimroseTrace
open PrimroseSkip
open PrimrosePoint
open PrimroseEquate
open PrimroseDepth
open PrimroseHole
open PrimrosePositive
open PrimrosePhysical
theorem edge (h : Double (U++V)) (e : Synced U V)
    (l : ∀ x, depth x<d → 0<tally U x) (v : (U++V).length < 2*2^d) :
    (U++V).length+1=2*2^d ∧ ∀ x, tally U x=(if depth x=d then 0 else 1) := by
  obtain ⟨g,b,z,s⟩ := shape h e (fun _ => (criterion h e).mpr l) v
  refine ⟨g,?_⟩
  intro x
  split
  next t => exact (missing h e x).mp (by rw [full_read x t,z])
  next t =>
    have w := height x
    have a := s _ (PrimroseSelect.sub (id : Box d → Box d) x)
      (by rw [PrimroseIndex.size,readout,NerineWide.length,columns,table_size];omega)
    rw [b] at a
    exact (ones h e x a).1

end Ternary.PrimroseEdge
