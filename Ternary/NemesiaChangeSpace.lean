import Ternary.NemesiaProperRotate

/-! Record translations of the entire ambient parameter list. -/
namespace Ternary.NemesiaChange
open Cycle Lift
set_option maxHeartbeats 20510000
set_option maxRecDepth 20516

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

abbrev Move (α : Type) := α → α → α → α

def Space (X : List α) (D : Move α) :=
  ∀ a ∈ X, ∀ b ∈ X, (X.map (D a b)).Perm X

def Bit (X : List α) (D : Move α) (f : α → Bool) :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ z ∈ X, f (D a b z) = (f a ^^ f b ^^ f z)

def Aff (X : List α) (D : Move α) (Q : List (Col α)) :=
  ∀ q ∈ Q, ∀ t, Bit X D (q t)

theorem is_bit {D : Move α} (h : Aff X D (q::Q)) (t : Fin 3) :
    Bit X D (q t) := h q List.mem_cons_self t

end Ternary.NemesiaChange
