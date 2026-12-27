import Ternary.CassowaryRate

/-! Invariance under separate changes of alphabet. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
def change (s t u : Order3) (F : Map3) : Map3 :=
  fun a b c => F (s.atOld a) (t.atOld b) (u.atOld c)

variable (s t u : Order3) (F : Map3)

theorem swap_other (c : Ink) :
    (u.atOld (c+1)=u.atOld c+1 ∧ u.atOld (c+2)=u.atOld c+2) ∨
    (u.atOld (c+1)=u.atOld c+2 ∧ u.atOld (c+2)=u.atOld c+1) := by
  have p : ∀ a b c : Ink, a≠b → a≠c → b≠c →
      (b=a+1 ∧ c=a+2) ∨ (b=a+2 ∧ c=a+1) := by decide +kernel
  obtain ⟨a,b,d⟩ := Xantus.turn c
  exact p _ _ _ (fun e => a (u.inj e)) (fun e => b (u.inj e)) (fun e => d (u.inj e))

theorem change_balance (c : Ink) :
    balance (change s t u F) c=relabel s t (balance F (u.atOld c)) := by
  funext x y
  rcases swap_other u c with ⟨p,q⟩|⟨p,q⟩ <;>
    simp [balance,change,relabel,p,q,bit,eq_comm]

theorem change_depth : depth (change s t u F)=relabel s t (depth F) := by
  funext x y
  exact u.sum (F (s.atOld x) (t.atOld y))

theorem change_debit_price (P E Z : Map2) :
    exactDebit (relabel s t P) (relabel s t E) (relabel s t Z) =
      relabel s t (exactDebit P E Z) := by
  have ht : tripleLine (relabel s t E)=relabel s t (tripleLine E) := rfl
  funext a b
  simp only [exactDebit,vacant,ht,change_row,change_col,mass2,change_area]
  rfl

theorem change_rate (c : Ink) :
    pageZ (rate (change s t u F)) c=relabel s t (pageZ (rate F) (u.atOld c)) := by
  change exactDebit (relabel s t (pageZ F (u.atOld c))) (depth (change s t u F))
    (balance (change s t u F) c)=_
  rw [change_depth,change_balance,change_debit_price]
  rfl

theorem change_face : face (change s t u F)=face F := by
  unfold face volume3
  simp only [change_rate,change_area]
  exact u.sum (fun a => area (pageZ (rate F) a))

theorem change_energy : energy (change s t u F)=energy F := by
  unfold energy
  rw [change_face,show turn (change s t u F)=change t u s (turn F) from rfl,change_face,
    show turn (change t u s (turn F))=change u s t (turn (turn F)) from rfl,change_face]

end Ternary.Cassowary
