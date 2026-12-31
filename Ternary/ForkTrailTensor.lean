import Ternary.ForkTrailWeights

/-! Tensoring multiplies both counts and weights. -/
namespace Ternary.ForkTrail
open Cycle Lift
set_option maxHeartbeats 9260000
set_option maxRecDepth 9266

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
theorem total (U : List (Seat P)) (V : List (Seat Q)) :
    (pair U V).length=U.length*V.length := by
  rw [pair,List.length_map,ForkCells.length]

theorem row (p : Seat P) (V : List (Seat Q)) :
    weight (V.map (cross p))=p.zone.length*weight V := by
  induction V with
  | nil => simp [zero]
  | cons q V ih => rw [List.map_cons,step,step,mul,ih,Nat.mul_add]

theorem areas (U : List (Seat P)) (V : List (Seat Q)) :
    weight (pair U V)=weight U*weight V := by
  induction U with
  | nil => simp [zero,pair,rect]
  | cons p U ih =>
    have u : pair (p::U) V=V.map (cross p)++pair U V := by
      simp [pair,ForkCells.cons,List.map_map,Function.comp_def]
    rw [u,plus,row,ih,step,Nat.add_mul]

theorem members {p : Seat (tensor P Q)} {U : List (Seat P)} {V : List (Seat Q)}
    (h : p∈pair U V) : ∃ a∈U, ∃ b∈V, p=cross a b := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
  exact ⟨a,(ForkCells.member.mp m).1,b,(ForkCells.member.mp m).2,rfl⟩

end Ternary.ForkTrail
