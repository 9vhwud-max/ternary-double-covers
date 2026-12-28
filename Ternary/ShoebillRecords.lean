import Ternary.ShoebillLayers

/-! All layers on the original panel family; in particular, sixty units on the fourth layer. -/
namespace Ternary.Shoebill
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
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

noncomputable def layer (k : Nat) (C : List (Box d)) :=
  mixCount k (fee C) (sumI (pin C)) (Fulvetta.moving C)

theorem mixed_layers {k : Nat} {H : List (List (Box (d+k)))} {P : List (Box (d+k))}
    (h : Mixed H.flatten P) (g : Solid H) (p : ∀ C∈H, Panel C) :
    bin (d+k) k*minimum d≤total (pack H P) (layer k) :=
  layers (packed h g p)

theorem four_stars {H : List (List (Box 6))} (h : Regular H) :
    60≤total H (layer 4) :=
  layers (d:=2) (k:=4) h

theorem pins (p : Panel A) (m : a∈A) : sumI (pin A)+pairs a=d := by
  have z (i : Fin d) : pin A i+isPair (axis a i)=1 := by
    rw [←side_read p m];have := (bounds p i).2.2;omega
  have y := congrArg sumI (funext z)
  rwa [sumI_add,sumI_pairs,Raven.uniform] at y

theorem bin_one (s : Nat) : bin s 1=s := by
  have t := pascal s 0
  simpa [bin] using t.symm

theorem bin_two (s : Nat) : 2*bin s 2+s=s*s := by
  have t := pascal s 1
  rw [bin_one] at t
  change s*(s-1)=2*bin s 2 at t
  have u : s*(s-1)+s=s*s := by
    cases s with
    | zero => rfl
    | succ s => rw [Nat.add_sub_cancel,Nat.mul_succ (s+1) s]
  omega

theorem one (C : List (Box d)) : sumI (oneStar C)=layer 1 C := by
  have f : oneStar C=fun i => fee C*pin C i+variesAt C i := by
    funext i;rw [oneStar,Nat.mul_comm]
  rw [f,sumI_add,sumI_mul,layer,mixCount,bin_one,bin,Nat.mul_one];rfl

theorem first_layer (V : List (List (Box d))) :
    sumI (sidePrice V)=total V (layer 1) := by
  unfold sidePrice
  rw [sumI_swap]
  simp only [one]

end Ternary.Shoebill
