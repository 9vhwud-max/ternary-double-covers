import Ternary.FruitcrowShape

/-! Counts on the windows with a prescribed set of non-star coordinates. -/
namespace Ternary.Fruitcrow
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

def sumAt : {d : Nat} → Pattern d → Signal d → Nat
  | 0, _, f => f ()
  | _+1, z, f =>
    if z.1 then sumAt z.2 (cut f (some 0))+sumAt z.2 (cut f (some 1))+
      sumAt z.2 (cut f (some 2)) else sumAt z.2 (cut f none)

def sizeAt : {d : Nat} → Pattern d → Nat
  | 0, _ => 1
  | _+1, z => if z.1 then 3*sizeAt z.2 else sizeAt z.2

theorem sum_unit (z : Pattern d) (a : Nat) :
    sumAt z (fun _ => a)=sizeAt z*a := by
  induction d with
  | zero => simp [sumAt,sizeAt]
  | succ d ih =>
    rw [sumAt,sizeAt]
    simp only [cut_def,ih]
    split <;> simp only [Nat.mul_assoc] <;> omega

theorem sum_plus (z : Pattern d) (f g : Signal d) :
    sumAt z (fun w => f w+g w)=sumAt z f+sumAt z g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have q (u) : sumAt z.2 (cut (fun w => f w+g w) u) =
        sumAt z.2 (cut f u)+sumAt z.2 (cut g u) := ih _ _ _
    simp only [sumAt,q]
    split <;> omega

theorem sum_mono (z : Pattern d) {f g : Signal d} (e : ∀ w, f w≤g w) :
    sumAt z f≤sumAt z g := by
  induction d with
  | zero => exact e ()
  | succ d ih =>
    have p (u) : sumAt z.2 (cut f u)≤sumAt z.2 (cut g u) := ih _ (fun w => e (u,w))
    rw [sumAt,sumAt]
    split
    · have := p (some 0);have := p (some 1);have := p (some 2);omega
    exact p _

end Ternary.Fruitcrow
