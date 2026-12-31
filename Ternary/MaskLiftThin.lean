import Ternary.MaskLiftCell

/-! Pinning and the small footprint of a thin mask. -/
namespace Ternary.MaskLift
open Cycle Lift
set_option maxHeartbeats 9080000
set_option maxRecDepth 9086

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
open TagLift (bonus)
theorem pin {M : Bits d} (y : Bits d) (f : Bits d → Nat) (K : Nat)
    (h : ∀ z, 0<f z → f z≤K ∧ ∀ i, M i=false → z i=y i) :
    area f≤K*bonus M := by
  rw [←MaskLift.count M y,←Marshjay.mul]
  apply Marshjay.mono
  intro z
  by_cases v : 0<f z
  · rw [inside (h z v).2,Nat.mul_one]
    exact (h z v).1
  omega

theorem small {M : Bits d} (a : ¬ Wide M) : bonus M≤2 := by
  induction d with
  | zero => exact Nat.le_succ _
  | succ d ih =>
    rw [bonus]
    cases m : M 0
    · rw [ite_eq_right Bool.false_ne_true,Nat.one_mul]
      apply ih
      rintro ⟨i,j,u,p,q⟩
      exact a ⟨i.succ,j.succ,fun t => u (Fin.succ_inj.mp t),p,q⟩
    have n (i : Fin d) : Marshjay.cut M i≠true :=
      fun v => a ⟨0,i.succ,Ne.symm (Fin.succ_ne_zero i),m,v⟩
    rw [TagLift.none_set _ n]
    decide

theorem thin {e : Colors d} {b : Box d} {y : Bits d}
    (p : base e y b=1) (a : ¬ Wide (mask e b)) :
    area (fun z => base e z b)≤2 := by
  have k := small a
  have v : area (fun z => base e z b)≤1*bonus (mask e b) := by
    apply pin y
    intro z u
    have g : base e z b=1 := (MaskShare.bit _ _).resolve_left (Nat.ne_of_gt u)
    exact ⟨Nat.le_of_eq g, fun _ h => MaskRule.exterior g p h⟩
  omega

end Ternary.MaskLift
