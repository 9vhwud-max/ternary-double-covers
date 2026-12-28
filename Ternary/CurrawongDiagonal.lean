import Ternary.CurrawongSum

/-! Subtract a diagonal and count both orientations of every term. -/
namespace Ternary.Currawong
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

theorem diagonal (s : Fin d → Fin d → Nat) :
    away s+sumI (fun i => s i i)=fullSum s := by
  have u (i : Fin d) : sumI (offMain s i)+s i i=sumI (s i) := by
    have e : (fun j => offMain s i j+s i i*(if j=i then 1 else 0))=s i := by
      funext j;by_cases k : j=i <;> simp [offMain,k]
    have y := congrArg sumI e
    rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at y
    exact y
  have t := congrArg sumI (funext u)
  rw [sumI_add] at t
  exact t

theorem product_sum (v w : Fin d → Nat) :
    fullSum (fun i j => v i*w j)=sumI v*sumI w := by
  have e : (fun i => v i*sumI w)=fun i => sumI w*v i := funext (fun _ => Nat.mul_comm _ _)
  unfold fullSum
  simp only [sumI_mul]
  rw [e,sumI_mul,Nat.mul_comm]

theorem left_sum (v : Fin (d+1) → Nat) :
    away (fun i _ : Fin (d+1) => v i)=d*sumI v := by
  have y := diagonal (fun i _ : Fin (d+1) => v i)
  simp only [fullSum,constant_sum,sumI_mul] at y
  change away (fun i _ : Fin (d+1) => v i)+sumI v=(d+1)*sumI v at y
  rw [Nat.succ_mul] at y
  omega

theorem right_sum (v : Fin (d+1) → Nat) :
    away (fun _ j : Fin (d+1) => v j)=d*sumI v := by
  have y := diagonal (fun _ j : Fin (d+1) => v j)
  simp only [fullSum,constant_sum] at y
  change away (fun _ j : Fin (d+1) => v j)+sumI v=(d+1)*sumI v at y
  rw [Nat.succ_mul] at y
  omega

theorem scalar_sum (d z : Nat) :
    away (fun _ _ : Fin (d+1) => z)=d*((d+1)*z) := by
  rw [left_sum,constant_sum]

end Ternary.Currawong
