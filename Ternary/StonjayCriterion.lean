import Ternary.StonjayPotential

/-! The projection criterion is equivalent to connectivity in the missing-cell graph. -/
namespace Ternary.Stonjay
open Cycle Lift
set_option maxHeartbeats 7250000
set_option maxRecDepth 7256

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

theorem necessity {E : Hue → Hue → Prop} {a b : Hue} (p : Able E a b) :
    Connected E a b := by
  obtain ⟨Q,m,h⟩ := p
  intro A B f
  have s : pairSum Q A B=pairSum (mark a b) A B := by
    unfold pairSum
    apply congrArg total
    funext u
    apply congrArg total
    funext v
    by_cases t : E u v
    · rw [h u v t]
    rw [f u v t,Int.sub_self,Int.mul_zero,Int.mul_zero]
  rw [orthogonal Q m,pairing] at s
  cases p : A a <;> cases q : B b <;> simp [weight,p,q] at s ⊢

theorem characterize (E : Hue → Hue → Prop) (a b : Hue) :
    Connected E a b ↔ Able E a b := ⟨route,necessity⟩

def projection (L : List (Box d)) (i j : Fin d) (u v : Hue) :=
  ∃ b∈L, tag (coord b i)=u ∧ tag (coord b j)=v

def Routed (L : List (Box d)) (e : Colors d) :=
  ∀ i j, i≠j → Connected (projection L i j) (e i) (e j)

theorem equivalence (L : List (Box d)) (e : Colors d) :
    Routed L e ↔ Isolated L e := by
  constructor
  · intro h i j n
    obtain ⟨Q,m,p⟩ := route (h i j n)
    exact ⟨Q,m,fun b k => p _ _ ⟨b,k,rfl,rfl⟩⟩
  intro h i j n
  obtain ⟨Q,m,p⟩ := h i j n
  apply necessity
  refine ⟨Q,m,?_⟩
  rintro _ _ ⟨b,k,rfl,rfl⟩
  exact p b k

end Ternary.Stonjay
