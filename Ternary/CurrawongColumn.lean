import Ternary.CurrawongDiagonal

/-! The double-star price has an off-diagonal square and two disjoint mixed terms. -/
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

theorem fixed_square (p : Panel A) :
    away (fun i j => pin A i*pin A j)=2*bin (sumI (pin A)) 2 := by
  have y (i : Fin d) : pin A i≤1 := by have := bounds p i;omega
  have e := Raven.sq (pin A) y
  have := bin_two (sumI (pin A))
  change Raven.square (pin A)=_
  omega

theorem zero_both (p : Panel A) (i : Fin d) :
    variesAt A i*pin A i=0 := by
  have t := bounds p i
  rcases show variesAt A i=0 ∨ pin A i=0 by omega with e|e <;> simp [e]

theorem cross (p : Panel A) :
    away (fun i j => variesAt A i*pin A j)=Fulvetta.moving A*sumI (pin A) ∧
    away (fun i j => pin A i*variesAt A j)=Fulvetta.moving A*sumI (pin A) := by
  constructor
  · rw [away_full _ (zero_both p),product_sum];rfl
  rw [away_full _ (fun i => (Nat.mul_comm _ _).trans (zero_both p i)),product_sum,Nat.mul_comm]
  rfl

theorem pair_sum (p : Panel A) : away (twoStar A)=2*layer 2 A := by
  have g := cross p
  unfold twoStar
  rw [drop_add,drop_add,drop_mul,fixed_square p,g.1,g.2]
  change _=2*(fee A*bin (sumI (pin A)) 2+Fulvetta.moving A*bin (sumI (pin A)) 1)
  rw [bin_one,Nat.mul_left_comm (fee A) 2]
  omega

end Ternary.Currawong
