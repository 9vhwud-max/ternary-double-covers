import Ternary.CliffwingFew

/-! No restriction on singleton and pair patterns within a template. -/
namespace Ternary.Cliffwing
open Cycle Lift
set_option maxHeartbeats 7020000
set_option maxRecDepth 7026

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing
open Waterjay
open Leafjay
open Limetail

def Templates (P : Family d) :=
  ∃ W : List (Point d), W.length≤4 ∧
    ∀ b, P b → ∃ w∈W, ∀ i : Fin d, coord w i=tag (coord b i)

theorem project {P : Family d} (p : Templates P) (i j : Fin d) : Few P i j := by
  obtain ⟨W,n,t⟩ := p
  refine ⟨W.map (fun w => (coord w i,coord w j)),by rw [List.length_map];exact n,?_⟩
  intro b h
  obtain ⟨w,u,e⟩ := t b h
  exact List.mem_map.mpr ⟨w,u,by rw [e i,e j]⟩

theorem template_bound {L : List (Box d)}
    (p : Templates (d:=d) (fun b => b∈L)) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    2^d+(k-1) ≤ L.length :=
  Leafjay.bound _ (local_test (fun i j _ _ _ => project p i j)) (fun _ t => t) hk c

theorem at_least_five {L : List (Box d)} (h : Double L) (e : L.length≤2^d) :
    ∃ i j : Fin d, i<j ∧ Full (fun b => b∈L) i ∧ Full (fun b => b∈L) j ∧
        ¬Few (fun b => b∈L) i j := by
  obtain ⟨i,j,q,u,v,t⟩ := failure h e
  exact ⟨i,j,q,u,v,fun y => t (test u v y)⟩

end Ternary.Cliffwing
