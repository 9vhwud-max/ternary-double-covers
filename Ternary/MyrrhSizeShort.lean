import Ternary.MyrrhFractionMoves

/-! The signal identifies all zero increments. -/
namespace Ternary.MyrrhSize
open Cycle Lift
set_option maxHeartbeats 12510000
set_option maxRecDepth 12516

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
open MyrrhShelf (val score)
open GroveReady (sumAt)
open GroveStage (Short Aligned)
open GrovePath (quiet silent)
variable {m n : Nat}
open MyrrhTotals (showAt real)
open MyrrhFraction (inner increments)
theorem short (a : Law D T F) (e : Move (showAt T x) x y) :
    Short (F+1) D.f x y := by
  by_cases u : x=y
  · subst y
    exact ⟨0,Nat.succ_pos _,rfl,iff_of_true rfl rfl⟩
  obtain ⟨_,t,h,_⟩ := increments a e u
  exact ⟨D.f y-D.f x,by omega,by omega,iff_of_false (by omega) u⟩

theorem both (a : Law D T F) (m : Move (showAt T x) x z)
    (n : Move (showAt T y) y z) (eq : D.f x=D.f y) :
    x=y ∨ (x≠z ∧ y≠z) := by
  by_cases t : x=z
  · by_cases u : y=z
    · exact Or.inl (t.trans u.symm)
    have h := (increments a n u).2.1
    rw [t] at eq
    omega
  by_cases u : y=z
  · have h := (increments a m t).2.1
    rw [u] at eq
    omega
  exact Or.inr ⟨t,u⟩

end Ternary.MyrrhSize
