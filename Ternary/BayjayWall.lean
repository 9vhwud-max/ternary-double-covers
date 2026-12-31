import Ternary.StonjayCriterion

/-! Every ternary word in a small cover yields a two-axis separating cut. -/
namespace Ternary.Bayjay
open Cycle Lift
set_option maxHeartbeats 7260000
set_option maxRecDepth 7266

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay
open Cloudjay
open Mossjay
open Pinejay
open Stonjay

def Wall (E : Hue → Hue → Prop) (a b : Hue) :=
  ∃ A B : Hue → Bool, A a≠B b ∧ ∀ u v, A u≠B v → E u v

theorem obstruction (E : Hue → Hue → Prop) (a b : Hue) :
    ¬Connected E a b ↔ Wall E a b := by
  constructor
  · intro n
    obtain ⟨A,p⟩ := Classical.not_forall.mp n
    obtain ⟨B,q⟩ := Classical.not_forall.mp p
    have h : Compatible E A B := Classical.byContradiction fun t => q (fun r => (t r).elim)
    exact ⟨A,B,fun v => q (fun _ => v),
      fun u v t => Classical.byContradiction (fun r => t (h _ _ r))⟩
  rintro ⟨A,B,n,p⟩ h
  apply n
  apply h
  intro u v t
  exact Classical.byContradiction (fun r => t (p u v r))

theorem wall_at_every_word {L : List (Box d)} (h : Double L) (m : L.length≤2^d)
    (e : Colors d) :
    ∃ i j, i≠j ∧ Wall (projection L i j) (e i) (e j) := by
  obtain ⟨i,j,n,t⟩ := defect h m e
  refine ⟨i,j,n,(obstruction _ _ _).mp ?_⟩
  intro p
  obtain ⟨Q,w,k⟩ := route p
  exact t ⟨Q,w,fun b s => k _ _ ⟨b,s,rfl,rfl⟩⟩

theorem strict {L : List (Box d)} {e : Colors d} (h : Double L)
    (p : Routed L e) : 2^d<L.length := Mossjay.strict h ((equivalence L e).mp p)

end Ternary.Bayjay
