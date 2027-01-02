import Ternary.NemesiaRemainderDecrease

/-! A failed column forces equality at the three-quarter target. -/
namespace Ternary.NemesiaRemainder
open Cycle Lift
set_option maxHeartbeats 20710000
set_option maxRecDepth 20716

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}
open NemesiaLayer
open NemesiaShift
open NemesiaTest
open NemesiaRestrict
open NemesiaHalves
open NemesiaStage
open NemesiaSpan
open NemesiaAverage
open NemesiaPair
open NemesiaParity
open NemesiaProject
open NemesiaSplit
open NemesiaUniform
open NemesiaFace
open NemesiaColour
open NemesiaPayment
open NemesiaScar
open NemesiaMatching
open NemesiaForce

theorem classify (h : Model 2 X Y D Q) (b : X.length≤2*2^Q.length) :
    Y.length=X.length ∨ 4*Y.length=3*X.length := by
  induction eqn : Q.length using Nat.strongRecOn generalizing Q X Y with
  | ind n ih =>
    by_cases u : Y.length=X.length
    · exact Or.inl u
    obtain ⟨q,hq,z,hz,e⟩ := missing h.sub (tight h b) h.grid u
    obtain ⟨R,r⟩ := rotate hq
    have a := perm_model h r
    have t := r.length_eq
    rw [t] at b
    apply Or.inr
    apply two_routes a hz e b
    intro i
    have v : R.length<n := by rw [List.length_cons] at t; omega
    have p := ih _ v (cut_model a i) (smaller a b i) rfl
    omega

end Ternary.NemesiaRemainder
