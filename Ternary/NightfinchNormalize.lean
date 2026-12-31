import Ternary.NightfinchVolume

/-! An exact formula for every signed exterior test. -/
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

theorem walk (i j : Fin d) (F : Weights d → Int)
    (t : ∀ z l, F z=factor i j z l*F (put z l (point 0))) (z : Weights d) :
    F z=volume i j z*F (origin d) := by
  have e : ∀ n, n≤d → ∀ v : Weights d, (∀ l, n≤l.val → v l=point 0) →
      F v=volume i j v*F (origin d) := by
    intro n
    induction n with
    | zero =>
      intro _ v p
      have a : v=origin d := funext fun l => p l (Nat.zero_le _)
      rw [a,unit,Int.one_mul]
    | succ n ih =>
      intro r v p
      let l : Fin d := ⟨n,r⟩
      have w (x : Fin d) (q : n≤x.val) : put v l (point 0) x=point 0 := by
        by_cases s : x=l
        · rw [s,self]
        have y : x.val≠n := fun e => s (Fin.ext e)
        rw [other _ _ s,p x (by omega)]
      rw [t v l,volume_step i j v l,ih (by omega) _ w,Int.mul_assoc]
  exact e d (Nat.le_refl _) z (fun l m => (Nat.not_lt_of_ge m l.isLt).elim)

theorem normalize {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Lock L i j a b)
    (e : Separates L i j a b) (z : Weights d) :
    coeff L i j a b z=volume i j z*coeff L i j a b (origin d) := by
  apply walk
  intro v l
  rw [factor]
  split
  · rename_i f
    rw [Int.one_mul]
    refine Swiftjay.restrict _ _ _ _ _ _ _ ?_
    intro c _
    unfold amount
    apply congrArg (fun x : Int => sign (coord c i)*sign (coord c j)*x)
    apply rest_eq
    intro t p q
    have w : t≠l := by rcases f with rfl|rfl <;> assumption
    simp only [values,other _ _ w]
  rename_i f
  have p : l≠i := fun a => f (.inl a)
  have q : l≠j := fun a => f (.inr a)
  have y := Glassjay.replace h r s e p q v (v l)
  rw [same] at y
  exact y

end Ternary.Nightfinch
