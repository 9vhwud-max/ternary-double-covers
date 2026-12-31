import Ternary.MistjayIdentity

/-! A distinguished covered point gives strictly positive total high price. -/
namespace Ternary.Icejay
open Cycle Lift
set_option maxHeartbeats 7300000
set_option maxRecDepth 7306

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Mistjay

theorem quiet_case (A : Book d) (r : Chart d) :
    quiet A r=0 ∨ quiet A r=level A r ∧
      ∀ b, value Query.hi A r b=value Query.lo A r b := by
  induction d with
  | zero => exact .inr ⟨rfl,fun _ => rfl⟩
  | succ d ih =>
    rcases ih A.2 r.2 with e|⟨e,u⟩
    · exact .inl (by rw [quiet,e,Nat.mul_zero])
    cases q : r.1 with
    | none => exact .inl (by simp [quiet,q,bonus])
    | some t =>
      refine .inr ⟨by simp [quiet,e,level,q,bonus],?_⟩
      intro b
      rw [value,value,q,Menu.frozen,u]

theorem low_sum (A : Book d) (r : Chart d) (L : List (Box d)) :
    level A r ∣ charge L Query.lo A r := by
  induction L with
  | nil => exact Nat.dvd_zero _
  | cons b L ih => exact Nat.dvd_add (low A r b) ih

theorem high_sum (A : Book d) (r : Chart d) (L : List (Box d))
    (p : 0<level A r) (t : 0<tally L (anchor A r)) :
    0<charge L Query.hi A r := by
  induction L with
  | nil => exact (Nat.not_lt_zero _ t).elim
  | cons b L ih =>
    change 0<hit b (anchor A r)+tally L (anchor A r) at t
    change 0<value Query.hi A r b+charge L Query.hi A r
    by_cases z : 0<hit b (anchor A r)
    · have l := high A r b p z
      omega
    have l := ih (by omega)
    omega

end Ternary.Icejay
