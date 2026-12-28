import Ternary.NeneSharp

/-! Changing the letter status of a fixed coordinate does not affect a projection. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

/-- Count pair positions, or pair positions at which no letter is tested. -/
def width : {d : Nat} → Pattern d → Nat
  | 0, _ => 0
  | _+1, r => if r.1 then width r.2+1 else width r.2

def missed : {d : Nat} → Pattern d → Pattern d → Nat
  | 0, _, _ => 0
  | _+1, r,z => if r.1 && !z.1 then missed r.2 z.2+1 else missed r.2 z.2

def agree : {d : Nat} → Pattern d → Pattern d → Pattern d → Prop
  | 0, _,_,_ => True
  | _+1, r,y,z => (r.1=true → y.1=z.1) ∧ agree r.2 y.2 z.2

theorem singleton {v} (h : Single L v) (z : Pattern (d+1))
    (f : Nat → Nat) (g : f 0=0) :
    sumAt z (sheet L f)=sumAt z.2 (sheet (Row L) f) := by
  have t (u) : cut (sheet L f) u=(fun w => f (overlap u (.one v)*total (Row L) (vol w))) :=
    funext (fun w => congrArg f (single_sum h u w))
  rw [sumAt];split
  · rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;>
      simp [t,overlap,Side.hit,g,sum_unit] <;> rfl
  rw [t,(by decide : ∀ v, overlap none (.one v)=1) v]
  simp only [Nat.one_mul];rfl

theorem invariant {y z : Pattern d} (h : fits A s) (p : agree s y z)
    (f : Nat → Nat) (g : f 0=0) :
    sumAt y (sheet A f)=sumAt z (sheet A f) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [fits] at h
    rw [agree] at p
    have u := h.1
    split at u
    · next e =>
      have q (a : Fin 3) := ih (sub_fits h.2 (crop_row A (some a))) p.2 f g
      have r := ih h.2 p.2 (shift f) (by simp [shift,g])
      simp only [sumAt,p.1 e,fixed,free u,q,r]
    obtain ⟨a,t⟩ := u
    rw [singleton t _ f g,singleton t _ f g]
    exact ih h.2 p.2 f g

end Ternary.Nunbird
