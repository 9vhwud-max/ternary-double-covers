import Ternary.RailSumFour

/-! The twenty support multiplicities add up to the third rank. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

private def flag3 (m i j k : Nat) :=
  if m=3 ∧ i=1 ∧ j=1 ∧ k=1 then 1 else 0

set_option maxHeartbeats 3600000 in
private theorem flags3 {m i j k l r s : Nat} (e : m=i+j+k+l+r+s)
    (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) (hk : k=0 ∨ k=1)
    (hl : l=0 ∨ l=1) (hr : r=0 ∨ r=1) (hs : s=0 ∨ s=1) :
    (if m=3 then 1 else 0)=
    flag3 m i j k+flag3 m i j l+flag3 m i j r+flag3 m i j s+
    flag3 m i k l+flag3 m i k r+flag3 m i k s+flag3 m i l r+
    flag3 m i l s+flag3 m i r s+flag3 m j k l+flag3 m j k r+
    flag3 m j k s+flag3 m j l r+flag3 m j l s+flag3 m j r s+
    flag3 m k l r+flag3 m k l s+flag3 m k r s+flag3 m l r s := by
  subst m
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 3200000 in
theorem rank3 (D : Seats A i j k l r s) :
    C A 3=
    count A i j k+count A i j l+count A i j r+count A i j s+
    count A i k l+count A i k r+count A i k s+count A i l r+
    count A i l s+count A i r s+count A j k l+count A j k r+
    count A j k s+count A j l r+count A j l s+count A j r s+
    count A k l r+count A k l s+count A k r s+count A l r s := by
  change total A (fun b => if pairs b=3 then 1 else 0)=_
  simp only [count,←total_plus]
  apply same; intro b _
  exact flags3 (digits D b) (wide_bit b i) (wide_bit b j) (wide_bit b k)
    (wide_bit b l) (wide_bit b r) (wide_bit b s)

end Ternary.Rail
