import Ternary.GlassjayReplace

/-! Normalize the exterior mass, with two positions omitted. -/
namespace Ternary.Nightfinch
open Cycle Lift
set_option maxHeartbeats 7510000
set_option maxRecDepth 7516

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}
open Scarletjay (Omits interpolate missing)
open Swiftjay (spot cell bucket amount coeff)
open Darkjay (Lock contrast)
open Inkbird (point)
open Wrenjay (Sees Separates line)
open Glassjay (take_out)

def origin (n : Nat) : Weights n := fun _ => point 0

def volume (i j : Fin d) (z : Weights d) :=
  rest i j (fun l => total (z l))

def factor (i j : Fin d) (z : Weights d) (l : Fin d) :=
  if l=i ∨ l=j then (1:Int) else total (z l)

theorem ones (d : Nat) : mulAll (n:=d) (fun _ => 1)=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mulAll,Int.one_mul]
    exact ih

theorem unit (i j : Fin d) : volume i j (origin d)=1 := by
  have h : (fun l => total (origin d l))=fun _ => (1:Int) := by
    funext l
    rfl
  have p (l : Fin d) : put (fun _ => (1:Int)) l 1=fun _ => 1 := same _ l
  rw [volume,h,rest,p,p,ones]

theorem volume_step (i j : Fin d) (z : Weights d) (l : Fin d) :
    volume i j z=factor i j z l*volume i j (put z l (point 0)) := by
  let v := fun t => total (z t)
  have e : (fun t => total (put z l (point 0) t))=put v l 1 := by
    funext t
    by_cases r : t=l
    · subst t
      rw [self,self]
      rfl
    rw [other _ _ r,other _ _ r]
  rw [volume,volume,e,factor]
  split
  · rename_i h
    rw [Int.one_mul]
    apply rest_eq
    intro t p q
    exact (other v 1 (by rcases h with rfl|rfl <;> assumption)).symm
  rename_i h
  have p : l≠i := fun a => h (.inl a)
  have q : l≠j := fun a => h (.inr a)
  have t := take_out v p q (v l)
  rw [same] at t
  exact t

end Ternary.Nightfinch
