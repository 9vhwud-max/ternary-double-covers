import Ternary.DawnjayLinks

/-! Signed realization of the sum and of a weighted difference. -/
namespace Ternary.Dawnjay
open Cycle Lift
set_option maxHeartbeats 7280000
set_option maxRecDepth 7286

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay

theorem drop {v : Hue → Int} {A : Book (d+1)} {r : Chart (d+1)} {R : Marked (d+1)}
    (h : Links v A r R) : Links v A.2 r.2 (forget R) := by
  intro i
  obtain ⟨Q,m,p⟩ := h i.succ
  refine ⟨Q,m,?_⟩
  rintro a s ⟨b,⟨t,w⟩,e⟩
  exact p a s ⟨(t,b),w,e⟩

def Even (A : Book d) (r : Chart d) (P : Family d) :=
  ∃ V : Point d → Int, mass V=2*(level A r : Int) ∧
    ∀ b, P b → act V b=(value Query.hi A r b : Int)+value Query.lo A r b

def Odd (v : Hue → Int) (A : Book d) (r : Chart d) (R : Marked d) :=
  ∃ w : Hue → Point d → Int, Balanced w ∧
    ∀ a b, R a b → act (w a) b=v a*((value Query.hi A r b : Int)-value Query.lo A r b)

theorem origin (A : Book 0) (r : Chart 0) (P : Family 0) : Even A r P :=
  ⟨fun _ => 2,rfl,fun _ _ => rfl⟩

theorem idle (v : Hue → Int) (A : Book 0) (r : Chart 0) (R : Marked 0) : Odd v A r R := by
  refine ⟨fun _ _ => 0,fun _ => rfl,?_⟩
  intro a b _
  simp only [value,Int.sub_self,Int.mul_zero]
  rfl

end Ternary.Dawnjay
