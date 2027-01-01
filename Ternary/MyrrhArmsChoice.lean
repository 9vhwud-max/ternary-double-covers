import Ternary.MyrrhArmsPair

/-! The moved factor determines an interval for every valid address. -/
namespace Ternary.MyrrhArms
open Cycle Lift
set_option maxHeartbeats 12330000
set_option maxRecDepth 12336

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
open MyrrhColor (mount side arm head)
open MyrrhBase (old reserve)
open MyrrhAtlas (Turns seat)
open MyrrhSeal (combine)
open MyrrhPlace (route push)
open MyrrhCrown (node tag left right riseL riseR fork apart steps)
variable {A : Packet P k x} {B : Packet P k y} {c : P.Key → Nat}
theorem first (a : steps c A) (b : steps c B)
    {l : P.Key} (m : l∈A.extra) (t : route (fork a b) i (false,l,y)) :
    i<k ∧ route A i l := by
  rcases turn a b t with h|⟨s,w,e,f⟩|⟨s,w,e,f⟩
  · cases h
  · have u : l=w := (Prod.mk.inj (Prod.mk.inj f).2).1
    exact ⟨s,u.symm ▸ e⟩
  exact False.elim (MyrrhSeed.away A m (Prod.mk.inj (Prod.mk.inj f).2).1)

theorem second (a : steps c A) (b : steps c B)
    {r : P.Key} (m : r∈B.extra) (t : route (fork a b) i (false,x,r)) :
    k≤i ∧ route B (i-k) r := by
  rcases turn a b t with h|⟨s,w,e,f⟩|⟨s,w,e,f⟩
  · cases h
  · exact False.elim (MyrrhSeed.away B m (Prod.mk.inj (Prod.mk.inj f).2).2)
  have u : r=w := (Prod.mk.inj (Prod.mk.inj f).2).2
  exact ⟨s,u.symm ▸ e⟩

end Ternary.MyrrhArms
