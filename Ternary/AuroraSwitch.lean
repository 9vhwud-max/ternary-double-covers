import Ternary.AuroraJoint
import Ternary.AuroraSeries

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {A : Bands d}

theorem validAlt : Valid 10 alternator := by
  intro a b;unfold alternator;omega

theorem altCosts :
    billOf 0 alternator = 5 ∧ billOf 1 alternator = 5363 ∧
    billOf 2 alternator = 5622446 ∧ billOf 3 alternator = 5827719596 := by
  have := closed 0
  have := closed 1
  have := closed 2
  have := closed 3
  omega

theorem recoverHeavy (h : Double L) (A : Bands d) :
    5*census 1 1 (dark L) ≤ census 1 1 (voidFee L A alternator) := by
  rw [←census_mul]
  apply census_mono
  intro x
  unfold dark;split
  · rename_i t
    have no : ¬ ∃ i, Gold L i x := by
      rintro ⟨i,g⟩
      have := positive h g.1.1 (by omega);omega
    rw [voidFee,ite_eq_right no,value,alternator];omega
  omega

/-- Unlike the table optimized for total bill, this one gives a joint
discount proportional to the heavy count. -/
theorem weighted (h : Double L) (w : Five L) (q : Covers L A) :
    5*census 1 1 (Junction.bill L) + 15*census 1 1 (dark L) ≤
      3*census 1 1 (value A alternator) := by
  have := transfer w q validAlt
  have := recoverHeavy h A
  omega

theorem costTwo (q : Good A) (r : A.length ≤ 2) :
    524288*census 1 1 (value A alternator) ≤ 2811223 * 4^d := by
  have t := grid A q alternator
  rcases (by omega : A.length=0 ∨ A.length=1 ∨ A.length=2) with e|e|e
  · rw [e,altCosts.1] at t;omega
  · rw [e,altCosts.2.1] at t;omega
  rw [e,altCosts.2.2.1] at t;omega

theorem costThree (q : Good A) (r : A.length ≤ 3) :
    268435456*census 1 1 (value A alternator) ≤ 1456929899 * 4^d := by
  by_cases e : A.length ≤ 2
  · have := costTwo q e;omega
  have t := grid A q alternator
  rw [show A.length=3 by omega,altCosts.2.2.2] at t;omega

theorem enough (h : Double L) (w : Five L) (q : Covers L A) {u t : Nat}
    (darkness : u ≤ census 1 1 (dark L) + t)
    (b : census 1 1 (value A alternator) + 95*t ≤ 95*u + 35*census 1 1 (residue L)) :
    2^d < L.length := by
  have := weighted h w q
  apply Surge.pay h w;omega

variable {g : Fin d → Window d → Nat}

theorem triggerTwo (h : Double L) (w : Five L) (r : (atlas L).length ≤ 2)
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (b : 2811223*4^d + 49807360*Prism.chosen g ≤ 49807360*census 1 1 (Prism.seen g) +
      18350080*census 1 1 (residue L)) :
    2^d < L.length := by
  have := costTwo (complete w).1 r
  apply enough h w (complete w) (Prism.union h ok);omega

theorem triggerThree (h : Double L) (w : Five L) (r : (atlas L).length ≤ 3)
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (b : 76680521*4^d + 1342177280*Prism.chosen g ≤
      1342177280*census 1 1 (Prism.seen g)) :
    2^d < L.length := by
  have := costThree (complete w).1 r
  apply enough h w (complete w) (Prism.union h ok);omega

theorem improved :
    2811223*1342177280 < 76680521*49807360 ∧ 76680521*35 < 2*1342177280 := by decide +kernel

theorem fuse {n : Nat} {R : List (Box (n+1))} {g : Fin (n+1) → Window (n+1) → Nat}
    (h : Double R) (w : Five R) (s : Selector n)
    (ok : ∀ i x, g i x ≤ Prism.source R i x)
    (b : 12*census 1 1 (value (atlas R) alternator) + 1140*Prism.chosen g ≤
      1140*joined R s g + 420*census 1 1 (rest R s) + 5*carryOver R) :
    2^(n+1) < R.length := by
  have := weighted h w (complete w)
  have := Surge.surplus h w
  have := compulsory h
  have := rest_le s h
  have a : joined R s g ≤ census 1 1 (dark R) + Prism.chosen g :=
    Prism.unionWith h ok _ (flagged_le s h)
  unfold carryOver at b
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Aurora
