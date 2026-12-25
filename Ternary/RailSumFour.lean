import Ternary.RailFinal

/-! The fifteen support multiplicities add up to the fourth rank. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

private def flag4 (m i j k l : Nat) :=
  if m=4 ∧ i=1 ∧ j=1 ∧ k=1 ∧ l=1 then 1 else 0

set_option maxHeartbeats 3600000 in
private theorem flags4 {m i j k l r s : Nat} (e : m=i+j+k+l+r+s)
    (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) (hk : k=0 ∨ k=1)
    (hl : l=0 ∨ l=1) (hr : r=0 ∨ r=1) (hs : s=0 ∨ s=1) :
    (if m=4 then 1 else 0)=
    flag4 m i j k l+flag4 m i j k r+flag4 m i j k s+flag4 m i j l r+
    flag4 m i j l s+flag4 m i j r s+flag4 m i k l r+flag4 m i k l s+
    flag4 m i k r s+flag4 m i l r s+flag4 m j k l r+flag4 m j k l s+
    flag4 m j k r s+flag4 m j l r s+flag4 m k l r s := by
  subst m
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 3200000 in
theorem rank4 (D : Seats A i j k l r s) :
    C A 4=
    quad A i j k l+quad A i j k r+quad A i j k s+quad A i j l r+
    quad A i j l s+quad A i j r s+quad A i k l r+quad A i k l s+
    quad A i k r s+quad A i l r s+quad A j k l r+quad A j k l s+
    quad A j k r s+quad A j l r s+quad A k l r s := by
  change total A (fun b => if pairs b=4 then 1 else 0)=_
  simp only [quad,←total_plus]
  apply same; intro b _
  exact flags4 (digits D b) (wide_bit b i) (wide_bit b j) (wide_bit b k)
    (wide_bit b l) (wide_bit b r) (wide_bit b s)

end Ternary.Rail
