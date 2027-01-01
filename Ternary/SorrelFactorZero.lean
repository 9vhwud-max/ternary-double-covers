import Ternary.SorrelSquareGap

/-! A separating axis kills every term at one. -/
namespace Ternary.SorrelFactor
open Cycle Lift
set_option maxHeartbeats 14330000
set_option maxRecDepth 14336

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelGenerator (score)
variable [DecidableEq ι]
open SorrelOutput (row P D)
open SorrelGram (two)
open SorrelSquare (gap)
theorem vanish (h : Sep I w L) (b : Rat) :
    tri L (whole I w b 1)=0 := by
  unfold tri
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  intro e t
  obtain ⟨u,v,k⟩ := SorrelRows.good t
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  intro x j
  split
  · next s =>
    obtain ⟨i,m,r⟩ := h _ j _ u _ v s.1 s.2 k
    apply SorrelProduct.vanish m
    exact SorrelLift.veto b r
  rfl

theorem value (h : Sep I w L) (d : L.Nodup) (b : Rat) :
    evalQ I.length (gap I w L b) 1=0 := by
  rw [SorrelSquare.exactGap I w d,vanish h]

end Ternary.SorrelFactor
