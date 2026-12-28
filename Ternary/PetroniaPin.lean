import Ternary.PetroniaMove

/-! Pinning all but one singleton separates distinct suffixes. -/
namespace Ternary.Petronia
open Lower Chart
set_option maxHeartbeats 2710000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

def setPin : Side → Cut → Cut
  | .one i, _ => some i
  | .omitOne _, u => u

def pin : {d : Nat} → Box d → Window d → Window d
  | 0, _, _ => ()
  | _+1, b, w => (setPin b.1 w.1, pin b.2 w.2)

theorem pin_step (s t : Side) (u : Cut) (he : lid s=lid t) :
    overlap (setPin s u) t=overlap (if isPair s=1 then u else none) t := by
  cases u with
  | none => cases s <;> cases t <;> rename_i i j <;> revert he i j <;> decide
  | some a => cases s <;> cases t <;> rename_i i j <;> revert he a i j <;> decide

theorem pin_same (h : label b=label c) (w : Window d) :
    vol (pin b w) c=vol (veil b w) c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hs : lid b.1=lid c.1 := congrArg (fun e : Sheet (d+1) => e.1) h
    have ht : label b.2=label c.2 := congrArg (fun e : Sheet (d+1) => e.2) h
    simp only [pin,veil,vol,pin_step _ _ _ hs,ih ht]

theorem pin_diff (h : Aligned (label b) (label c)) (ne : label b≠label c) (w : Window d) :
    vol (pin b w) c=0 := by
  have no (s t : Side) (u : Cut) (hs : admits none (lid s)=admits none (lid t))
      (hne : lid s≠lid t) : overlap (setPin s u) t=0 := by
    cases u with
    | none => cases s <;> cases t <;> rename_i i j <;> revert hs hne i j <;> decide
    | some a => cases s <;> cases t <;> rename_i i j <;> revert hs hne a i j <;> decide
  induction d with
  | zero => exact False.elim (ne rfl)
  | succ d ih =>
    by_cases he : lid b.1=lid c.1
    · have ht : label b.2≠label c.2 := fun hv => ne (Prod.ext he hv)
      simp only [pin,vol,ih h.2 ht,Nat.mul_zero]
    simp only [pin,vol,no _ _ _ h.1 he,Nat.zero_mul]

end Ternary.Petronia
