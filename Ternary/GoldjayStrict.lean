import Ternary.GoldjayLedger

/-! A strict lower bound from five global tag words. -/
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

/-- A certificate is just a list of at most five tag words, not a partition of the axes. -/
def FiveWords (L : List (Box d)) :=
  ∃ U : List (Point d), U.length≤5 ∧
    ∀ b∈L, ∃ w∈U, ∀ i : Fin d, coord w i=Amberwing.tag (coord b i)

theorem label_slots {L : List (Box d)} (p : FiveWords L) :
    ∃ W : Labels d, Based W L := by
  obtain ⟨U,n,q⟩ := p
  let W : Labels d := fun t i =>
    if h : t.val<U.length then coord U[t.val] i else 0
  refine ⟨W,?_⟩
  intro b m
  obtain ⟨w,v,r⟩ := q b m
  obtain ⟨j,k,e⟩ := List.mem_iff_getElem.mp v
  refine ⟨⟨j,by omega⟩,?_⟩
  funext i
  simp only [W,k,dite_true,e]
  exact r i

theorem strict {L : List (Box d)} (h : Double L) (p : FiveWords L) :
    2^d<L.length := by
  obtain ⟨W,s⟩ := label_slots p
  obtain ⟨g,q,v⟩ := exact_data W L s (k:=2) h
  rw [←q]
  exact Sunjay.strict W g v

theorem many {L : List (Box d)} (h : ∀ x, tally L x=k) (r : 3≤k)
    (p : FiveWords L) : 5*2^d≤4*L.length := by
  obtain ⟨W,s⟩ := label_slots p
  obtain ⟨g,q,v⟩ := exact_data W L s h
  rw [←q]
  exact Sunjay.scaled W g v r

theorem six_required {L : List (Box d)} (h : Double L) (p : L.length≤2^d) :
    ¬FiveWords L := fun g => (Nat.not_lt_of_ge p) (strict h g)

end Ternary.Goldjay
