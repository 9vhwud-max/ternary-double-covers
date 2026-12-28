import Ternary.RailbirdOrder

/-! A trailing block can eliminate every internal rounding loss. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem late_price (f : Signal d) (p : ∀ w, f w≤1) {k} (h : d≤k) :
    save (late k f)=2^(k-d)*census 1 1 f := by
  induction d with
  | zero =>
    rw [late,uniform,Nat.mod_eq_of_lt (show f ()<2 from Nat.lt_succ_of_le (p ()))]
    rfl
  | succ d ih =>
    have x : 2^(k-d)=2*2^(k-(d+1)) := by
      rw [show k-d=k-(d+1)+1 from by omega,Nat.pow_succ,Nat.mul_comm]
    have y (u : Cut) :
        save (cut (d:=k+d) (late k f) u) = 2^(k-d)*census 1 1 (cut f u) := by
      rw [late_cut];exact ih _ (fun w => p (u,w)) (by omega)
    have a : Greylag.four (fun u => save (cut (d:=k+d) (late k f) u)) =
        2^(k-d)*census 1 1 f := by
      rw [←four_census]
      simp only [y,Greylag.four,Nat.mul_add]
    change save (d:=k+d+1) (late k f)=_
    rw [save,a,x,Nat.mul_assoc]
    omega

theorem swap (f : Signal d) (p : ∀ w, f w≤1) :
    save (early f d)=2^d*save f ∧ save (late d f)=census 1 1 f :=
  ⟨early_price _ _,by rw [late_price f p (Nat.le_refl _),Nat.sub_self,Nat.pow_zero,Nat.one_mul]⟩

end Ternary.Railbird
