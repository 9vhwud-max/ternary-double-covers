import Ternary.NunbirdNumbers

/-! A broad high bit costs at least one extra unit at the critical size. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

def highs (V : List (List (Box 3))) : Signal 3 := fun w => total V (fun C => bit C w)
def lows (V : List (List (Box 3))) : Signal 3 := fun w => total V (fun C => firstBit C w)

def Broad (P : List (Box 3)) := 3≤P.length ∧ 2≤width (shape P)

theorem upper (u : ∀ P∈V, Panel P ∧ Twice P ∧ Broad P) :
    Ledger (highs V) (Railbird.base V bit) (V≠[]) := by
  induction V with
  | nil =>
    rw [show (([] : List (List (Box 3)))≠[])=False by simp]
    exact ledger_empty
  | cons P V ih =>
    obtain ⟨h,p,l,r⟩ := u P List.mem_cons_self
    have e := wide_test (fitting h) p l r
    have t := exact_save h p
    have y : Greylag.live P=1 := by simp [Greylag.live,show P.length≠0 by omega]
    rw [show P.length-1=save (bit P) by omega] at e
    have g := ledger_add e (ih (fun _ m => u _ (List.mem_cons_of_mem _ m)))
    rw [show (True ∨ V≠[])=(P::V≠[]) by simp] at g
    exact g

theorem lower_table (u : ∀ P∈V, Panel P) :
    Ledger (lows V) V.length False := by
  induction V with
  | nil => exact ledger_empty
  | cons P V ih =>
    have g := ledger_add (low_test (u P List.mem_cons_self))
      (ih (fun _ m => u _ (List.mem_cons_of_mem _ m)))
    rw [show (False ∨ False)=False by simp,Nat.add_comm] at g
    exact g

theorem broad_price {W : List (List (Box 3))} (p : ∀ C∈V, Panel C ∧ Twice C ∧ Broad C)
    (q : ∀ C∈W, Panel C) (s : ∀ w, 1≤highs V w+lows W w) :
    7≤Railbird.base V bit+W.length ∧ (V≠[] → 8≤Railbird.base V bit+W.length) := by
  have t := obstruction (ledger_add (upper p) (lower_table q)) s
  exact ⟨t.1,fun g => t.2 (.inl g)⟩

end Ternary.Nunbird
