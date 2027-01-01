import Ternary.SorrelSupplyPrice

/-! Admissibility at one geometric evaluation. -/
namespace Ternary.SorrelMetrics
open Cycle Lift
set_option maxHeartbeats 14490000
set_option maxRecDepth 14496

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
variable {Y X : Rat}
open SorrelSupply (bulk tar bud)
open SorrelSeries (Code)
open SorrelTags (Sep)
open SorrelOutput (P D)
open SorrelSquare (gap)
variable [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}
def Fit (b Y : Rat) : Prop :=
  1≤Y ∧ b*(half*(Y^4-1))≤1 ∧ b^3*tar Y≤Y

theorem point (h : Sep I w L) (d : L.Nodup) (p : 1≤b) (q : Fit b Y) :
    Bound ((Y^I.length)⁻¹*evalQ I.length (gap I w L b) (Y^4)) (bud I.length b) := by
  have t : 0≤half*(Y^4-1) :=
    Rat.mul_nonneg (by decide +kernel) ((Rat.le_iff_sub_nonneg _ _).mp (pOne q.1 4))
  have a := SorrelIdentity.transfer p t q.2.1 h d
  have k : 2*(half*(Y^4-1))=Y^4-1 := by
    rw [←Rat.mul_assoc,show (2:Rat)*half=1 by decide +kernel,Rat.one_mul]
  rw [k,show 1+(Y^4-1)=Y^4 by grind] at a
  exact SorrelSupply.priced (by grind) q.1 q.2.2 a

end Ternary.SorrelMetrics
