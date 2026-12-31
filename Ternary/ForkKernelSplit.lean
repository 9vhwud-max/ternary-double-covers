import Ternary.ForkBlendFive

/-! Retiling a finite zone at equal cost. -/
namespace Ternary.ForkKernel
open Cycle Lift
set_option maxHeartbeats 9350000
set_option maxRecDepth 9356

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
open ForkBlend (board cell block pitch)
def arm (Z : List (Fin 8)) (p : Box 3) (R : List (Box 3))
    (n : Z.Nodup) (m : 1+R.length=Z.length)
    (h : ∀ i j k : Fin 3, tally (Z.map cell) (i,j,k,())=
      hit p (i,j,k,())+tally R (i,j,k,())) : Seat board where
  live := p
  zone := Z
  distinct := n
  cut := by
    refine ⟨R,m.trans (List.length_map (f:=cell) (as:=Z)).symm,?_⟩
    rintro ⟨i,j,k,⟨⟩⟩
    exact h i j k

theorem valid (p : Seat board) (s : List (Fin 8)) (e : p.zone=s)
    (h : (∀ x∈s, pitch x+4≤4*s.length) ∧
      ∀ x∈s, ∀ y∈s, pitch x%s.length=pitch y%s.length → x=y) : Modular pitch p := by
  unfold Modular Good
  rw [e]
  exact ⟨⟨h.1,fun x u y v w => h.2 x u y v (congrArg (· % s.length) w)⟩,h.2⟩

end Ternary.ForkKernel
