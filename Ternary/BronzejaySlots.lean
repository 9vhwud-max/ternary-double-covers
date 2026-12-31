import Ternary.AcornjayTriple

/-! Under the two-occurrence hypothesis none of six slots can repeat a letter three times. -/
namespace Ternary.Bronzejay
open Cycle Lift
set_option maxHeartbeats 7610000
set_option maxRecDepth 7616

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)
open Rushjay (Cap)
open Wrenjay (Sees Separates)
open Shalejay (all_squares)
open Acornjay (Triple)

abbrev Six := Fin 6
abbrev Atlas (n : Nat) := Six → Colors n

def Uses (L : List (Box d)) (W : Atlas d) :=
  ∀ c∈L, ∃ t, word c=W t

def Twice (w : Six → Hue) :=
  ∀ a, ∃ u v, u≠v ∧ w u=a ∧ w v=a

def Balanced (W : Atlas d) := ∀ i, Twice (fun t => W t i)

theorem no_three {w : Six → Hue} (h : Twice w) {u v z : Six} (p : u≠v)
    (q : u≠z) (r : v≠z) (m : w u=w v) (n : w u=w z) : False := by
  let x := alt (w u) false
  let y := alt (w u) true
  have a : x≠w u := away _ _
  have b : y≠w u := away _ _
  have c : x≠y := fun t => Bool.false_ne_true (Rainjay.alt_inj _ _ _ t)
  obtain ⟨i,j,g,h1,h2⟩ := h x
  obtain ⟨s,t,k,h3,h4⟩ := h y
  have h' : [u,v,z,i,j,s,t].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have e : [u,v,z,i,j,s,t] ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
  have l := h'.length_le_of_subset e
  rw [List.length_finRange] at l
  exact (by decide : ¬7≤6) l

end Ternary.Bronzejay
