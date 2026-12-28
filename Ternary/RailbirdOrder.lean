import Ternary.RailbirdCollision

/-! Moving all unused coordinates across an arbitrary signal. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

/-- Put k invisible coordinates after, or before, the original
coordinates. The saving need not be the same in the two orders. -/
def late (k : Nat) : {d : Nat} → Signal d → Signal (k+d)
  | 0, f => fun _ => f ()
  | _+1, f => fun w => late k (cut f w.1) w.2

def early (f : Signal d) : (k : Nat) → Signal (d+k)
  | 0 => f
  | k+1 => fun w => early f k w.2

theorem early_price (f : Signal d) (k : Nat) :
    save (early f k)=2^k*save f := by
  induction k with
  | zero => simp [early]
  | succ k ih =>
    have e (u : Cut) : cut (early f (k+1)) u=early f k := by
      funext w;rw [cut_def,early]
    rw [save]
    simp only [e,Greylag.four,ih,Nat.pow_succ,Nat.mul_right_comm (2^k) 2]
    omega

theorem uniform (k a : Nat) : save (d:=k) (fun _ => a)=2^k*(a%2) := by
  induction k with
  | zero => simp [save]
  | succ k ih =>
    rw [save]
    simp only [cut_def,Greylag.four,ih,Nat.pow_succ,Nat.mul_right_comm (2^k) 2]
    omega

theorem late_cut (f : Signal (d+1)) (k : Nat) (u) :
    cut (d:=k+d) (late k f) u=late k (cut f u) := by
  funext w;rw [cut_def,late]

theorem four_census (f : Signal (d+1)) :
    Greylag.four (fun u => census 1 1 (cut f u))=census 1 1 f := by
  simp only [census,Nat.one_mul,census_add,Greylag.four,cut_def]
  ac_rfl

end Ternary.Railbird
