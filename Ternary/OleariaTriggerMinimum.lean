import Ternary.OleariaTriggerShortest

/-! Bound the pin count by the shortest possible trigger size. -/
namespace Ternary.OleariaTrigger
open Cycle Lift
set_option maxHeartbeats 21320000
set_option maxRecDepth 21326

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
def Delayed (u a k : Nat) (X : List α) (P : List (α → Bool)) :=
  ∀ Q, Q.Sublist P → a*bill X Q=2*u → k≤Q.length

theorem minimum (v : 0<a) (h : Jump u a X P) (l : Delayed u a k X P)
    (e : P.Sublist Q) (t : a*bill X P=2*u) : k≤pins X Q := by
  obtain ⟨S,c,d⟩ := shortest (Nat.le_refl _) h t
  exact Nat.le_trans (l S c d.1) (OleariaIncrease.witness (c.trans e) (full v d))

end Ternary.OleariaTrigger
