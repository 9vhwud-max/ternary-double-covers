import Ternary.PriceOffsetRich

/-! Six slots permit at most one rich nonowner color. -/
namespace Ternary.PriceBalance
open Cycle Lift
set_option maxHeartbeats 8690000
set_option maxRecDepth 8696

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
open PriceMap (Plane Cross)
open PriceAffine (colors alternative transpose two_only pick)
open PriceOffset (Rich)
theorem unique {u : Six → Hue} {s : Six} {a b : Hue} (p : Rich u a) (q : Rich u b)
    (e : a≠u s) (f : b≠u s) : a=b := by
  apply Classical.byContradiction
  intro n
  obtain ⟨r,t,w,A,B,C,D,E,F⟩ := p
  obtain ⟨j,k,l,G,H,I,J,K,L⟩ := q
  have h : [s,r,t,w,j,k,l].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have m : [s,r,t,w,j,k,l] ⊆ List.finRange 6 := by
    intro x _
    exact List.mem_finRange x
  have a0 := h.length_le_of_subset m
  simp only [List.length_cons,List.length_nil,List.length_finRange] at a0
  contradiction

end Ternary.PriceBalance
