import Ternary.JuniperjayAverage

/-! Produce a pair of selected bits with a nonzero mixed difference. -/
namespace Ternary.Juniperjay
open Cycle Lift
set_option maxHeartbeats 7080000
set_option maxRecDepth 7086

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}

def Interaction (W : Labels d) (g : Ledger d) (e : Colors d)
    (t : Slot) (i j : Fin d) :=
  i≠j ∧ special e (W t) i=true ∧ special e (W t) j=true ∧
    ∃ x, bend (g t) i j x≠0

theorem extract (W : Labels d) (g : Ledger d) (e : Colors d)
    (p : ¬∀ t, Flat (special e (W t)) (g t)) :
    ∃ t i j, Interaction W g e t i j := by
  obtain ⟨t,h⟩ := Classical.not_forall.mp p
  obtain ⟨i,u⟩ := Classical.not_forall.mp h
  obtain ⟨j,v⟩ := Classical.not_forall.mp u
  have r : ¬∀ x, bend (g t) i j x=0 := fun q => v (fun _ _ _ => q)
  exact ⟨t,i,j,by grind,by grind,by grind,Classical.not_forall.mp r⟩

theorem necessary (W : Labels d) (g : Ledger d) (h : Covers W g 2)
    (s : cost g≤2^d) (e : Colors d) :
    ∃ t i j, Interaction W g e t i j := by
  apply extract
  intro z
  have u := flat W g h e z
  omega

end Ternary.Juniperjay
