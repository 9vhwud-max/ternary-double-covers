import Ternary.NemesiaDeleteMiss

/-! The ambient list has both readings of every current trit. -/
namespace Ternary.NemesiaProper
open Cycle Lift
set_option maxHeartbeats 20500000
set_option maxRecDepth 20506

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

def Varies (X : List α) (f : α → Bool) :=
  (∃ z ∈ X, f z=true) ∧ ∃ z ∈ X, f z=false

theorem changes (hk : 0<k) (s : Y.Sublist X) (h : Grid k (q::Q) Y)
    (u : Proper (q::Q) Y) (t : Fin 3) : Varies X (q t) := by
  obtain ⟨a,ha,w⟩ := yes_at hk h t
  obtain ⟨b,hb,v⟩ := no_at hk h u t
  exact ⟨⟨a,s.subset ha,w⟩,⟨b,s.subset hb,v⟩⟩

end Ternary.NemesiaProper
