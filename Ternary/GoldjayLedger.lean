import Ternary.SnowjayInsert

/-! Translate occurrences into five binary multiplicity tables. -/
namespace Ternary.Goldjay
open Cycle Lift
set_option maxHeartbeats 7160000
set_option maxRecDepth 7166

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay
open Kitejay
open Sunjay
open Waterjay (coord)
open Snowjay

def Based (W : Labels d) (L : List (Box d)) :=
  ∀ b∈L, ∃ t, W t=word b

theorem plus5 (a b : Slot → Nat) :
    five (fun t => a t+b t)=five a+five b := by
  simp only [five]
  omega

theorem plus_cost (f g : Ledger d) :
    cost (fun t x => f t x+g t x)=cost f+cost g := by
  simp only [cost,Marshjay.add,plus5]

theorem ledger (W : Labels d) (L : List (Box d)) (s : Based W L) :
    ∃ g : Ledger d, cost g=L.length ∧
      ∀ x, five (fun t => g t (observe (W t) x))=tally L (input x) := by
  induction L with
  | nil =>
    refine ⟨fun _ _ => 0,?_,fun _ => rfl⟩
    simp [cost,five,Marshjay.const]
  | cons b L ih =>
    obtain ⟨u,m⟩ := s b (by simp)
    obtain ⟨g,a,e⟩ := ih (fun c k => s c (List.mem_cons_of_mem _ k))
    refine ⟨fun t x => entry b u t x + g t x,?_,?_⟩
    · rw [plus_cost,token,a,List.length_cons,Nat.add_comm]
    intro x
    rw [plus5 (fun t => entry b u t (observe (W t) x)) (fun t => g t (observe (W t) x)),
      counted W b u m,e]
    rfl

theorem exact_data (W : Labels d) (L : List (Box d)) (s : Based W L)
    (h : ∀ x, tally L x=k) : ∃ g, cost g=L.length ∧ Covers W g k := by
  obtain ⟨g,m,p⟩ := ledger W L s
  exact ⟨g,m,fun x => (p x).trans (h _)⟩

end Ternary.Goldjay
