import Ternary.CurrawongTransfer

/-! Ordered pair sums with the diagonal excluded. -/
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

def offMain (u : Fin d → Fin d → Nat) (i j : Fin d) := if j=i then 0 else u i j

def fullSum (u : Fin d → Fin d → Nat) := sumI (fun i => sumI (u i))
def away (u : Fin d → Fin d → Nat) := fullSum (offMain u)

theorem full_plus (s t : Fin d → Fin d → Nat) :
    fullSum (fun i j => s i j+t i j)=fullSum s+fullSum t := by
  simp only [fullSum,sumI_add]

theorem full_scale (z : Nat) (s : Fin d → Fin d → Nat) :
    fullSum (fun i j => z*s i j)=z*fullSum s := by
  simp only [fullSum,sumI_mul]

theorem drop_add (s t : Fin d → Fin d → Nat) :
    away (fun i j => s i j+t i j)=away s+away t := by
  have z : offMain (fun i j => s i j+t i j)=fun i j => offMain s i j+offMain t i j := by
    funext i j;unfold offMain;split <;> rfl
  rw [away,z,full_plus];rfl

theorem drop_mul (z : Nat) (s : Fin d → Fin d → Nat) :
    away (fun i j => z*s i j)=z*away s := by
  have y : offMain (fun i j => z*s i j)=fun i j => z*offMain s i j := by
    funext i j;unfold offMain;split
    · rw [Nat.mul_zero]
    rfl
  rw [away,y,full_scale];rfl

theorem on_pairs (s t : Fin d → Fin d → Nat) (h : ∀ i j, i≠j → s i j≤t i j) :
    away s≤away t := by
  apply sumI_mono;intro i;apply sumI_mono;intro j
  unfold offMain;split
  · exact Nat.le_refl _
  next e => exact h i j (Ne.symm e)

theorem away_full (s : Fin d → Fin d → Nat) (h : ∀ i, s i i=0) :
    away s=fullSum s := by
  have y : offMain s=s := by
    funext i j;by_cases e : j=i <;> simp [offMain,e,h]
  rw [away,y]

end Ternary.Currawong
