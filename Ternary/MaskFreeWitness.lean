import Ternary.MaskRuleForce

/-! Charge unblocked binary vertices to occurrences at a common physical point. -/
namespace Ternary.MaskFree
open Cycle Lift
set_option maxHeartbeats 9070000
set_option maxRecDepth 9076

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
def witness (e : Colors d) (b c : Box d) (y : Bits d) :=
  if base e y b=1 ∧ base e y c=1 ∧ contact c (tip e b y)=1 then 1 else 0

theorem point {e : Colors d} {b : Box d} {y : Bits d} (p : base e y b=1) (c : Box d) :
    area (witness e b c)≤contact c (tip e b y) := by
  by_cases h : ∃ u, base e u b=1 ∧ base e u c=1 ∧ contact c (tip e b u)=1
  · obtain ⟨u,q,m,r⟩ := h
    have k (v) (a : v≠u) : witness e b c v=0 := by
      unfold witness; apply ite_eq_right
      rintro ⟨s,t,_⟩
      exact a (MaskRule.unique s q t m (by rw [MaskRule.stable s q]; exact r))
    rw [MaskTally.singleton k,MaskRule.stable p q,r]
    unfold witness; split <;> omega
  have z : witness e b c=fun _ => 0 :=
    funext fun v => ite_eq_right fun a => h ⟨v,a⟩
  simp [z,Marshjay.const]

theorem cap {L : List (Box d)} (h : Double L) {e : Colors d} {b : Box d} {y : Bits d}
    (p : base e y b=1) : area (fun z => gather L (fun c => witness e b c z))≤2 := by
  rw [←MaskWeight.integrate]
  exact Nat.le_trans (MaskWeight.increase L _ (fun c => contact c (tip e b y))
    (fun c _ => point p c)) (Nat.le_of_eq (h _))

end Ternary.MaskFree
