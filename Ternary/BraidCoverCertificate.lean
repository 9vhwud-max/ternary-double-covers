import Ternary.BraidCoverBounds

/-! A synchronized family with a common destination decoder. -/
namespace Ternary.BraidCover
open Cycle Lift
set_option maxHeartbeats 9730000
set_option maxRecDepth 9736

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
structure Cert (k F N h : Nat) (S : Meter X) : Prop where
  counted : ∀ x y, goes X x y → ∃ d a b, Rise S x y d a b ∧ Limits k F h d a b (x=y)
  sync : Sync S
  read : Decoder N S

theorem bound (s : Cert k F N h S) (p : Rise S x y d a b) :
    Limits k F h d a b (x=y) := by
  obtain ⟨r,l,m,q,u⟩ := s.counted _ _ p.move
  obtain ⟨rfl,rfl⟩ := BraidDeep.common p q rfl rfl
  have n := s.sync _ _ _ _ _ _ _ _ _ p q
  subst l
  exact u

theorem empty (k F N : Nat) : ∃ S : Meter BraidPly.zero, Cert k F N 0 S := by
  let S : Meter BraidPly.zero := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  refine ⟨S,?_,?_,?_⟩
  · intro x y _
    have e : x=y := by cases x; cases y; rfl
    subst y
    exact ⟨0,0,0,BraidDeep.idle S x,by constructor <;> simp⟩
  · intro x y u v d a b r t p q
    have i := p.height
    have j := q.height
    simp [S] at i j
    omega
  intro x y _ _ _ _ _ _
  cases x; cases y; rfl

end Ternary.BraidCover
