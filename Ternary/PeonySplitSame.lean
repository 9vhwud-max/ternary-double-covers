import Ternary.PeonySplitParity

/-! The whole answer table is determined by one basis cell. -/
namespace Ternary.PeonySplit
open Cycle Lift
set_option maxHeartbeats 22180000
set_option maxRecDepth 22186

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
def table (p : α → Bool) (R B : List (α → Bool)) (D : List (Entry α)) :=
  p::((R++B)++D.map Entry.out)

theorem same (h : Model X p R B D) (a : x∈X) (b : y∈X)
    (t : Agree (R++B) x y) : Agree (table p R B D) x y := by
  intro q v
  rcases List.mem_cons.mp v with rfl | e
  · rw [h.1.pivot _ a,h.1.pivot _ b]
    exact coincide t (fun _ w => List.mem_append_left _ w)
  rcases List.mem_append.mp e with l | r
  · exact t q l
  obtain ⟨d,u,rfl⟩ := List.mem_map.mp r
  obtain ⟨f,g,s⟩ := h.2 _ u
  rw [s _ a,s _ b,coincide t (f.append g).subset]

end Ternary.PeonySplit
