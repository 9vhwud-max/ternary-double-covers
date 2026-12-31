import Ternary.MistjayTransport

/-! Reflection for a menu with arbitrary tag-dependent displacements. -/
namespace Ternary.Mistjay
open Cycle Lift
set_option maxHeartbeats 7290000
set_option maxRecDepth 7296

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay

def charge (L : List (Box d)) (p : Query → Side → Nat) (A : Book d) (r : Chart d) :=
  (L.map (value p A r)).sum

theorem read (A : Book d) (r : Chart d) (P : Family d) {V : Point d → Int}
    (e : ∀ b, P b → act V b=(value Query.hi A r b : Int)+value Query.lo A r b)
    (L : List (Box d)) (u : ∀ b∈L, P b) :
    (L.map (act V)).sum=(charge L Query.hi A r : Int)+charge L Query.lo A r := by
  unfold charge
  induction L with
  | nil => rfl
  | cons b L ih =>
    have z := ih fun c j => u c (List.mem_cons_of_mem _ j)
    simp only [List.map_cons,List.sum_cons,e b (u b (by simp)),z,Int.natCast_add]
    omega

theorem reflection {A : Book d} {r : Chart d} {P : Family d} (h : Local A r P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (c : ∀ x, tally L x=k) :
    charge L Query.hi A r + charge L Query.lo A r = 2*k*level A r := by
  obtain ⟨V,v,j⟩ := (build A r P h).1
  have y := read A r P j L u
  rw [Emberjay.constant V c,v] at y
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

end Ternary.Mistjay
