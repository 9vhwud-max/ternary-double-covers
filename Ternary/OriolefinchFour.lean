import Ternary.OriolefinchVanish

/-! Four rows on a star cut with a repeated side have no common point. -/
namespace Ternary.Oriolefinch
open Lower Chart
set_option maxHeartbeats 4880000
set_option maxRecDepth 4886

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront

theorem twins_neq (k : Solid (d:=d+1) [l,m,n,r]) (p : port l.1 none=true)
    (q : port m.1 none=true) : ¬∀ y, hit l.2 y=hit m.2 y := by
  intro t
  apply pair_forbidden (a:=l.2) (b:=m.2) (s:=l.1) (t:=m.1)
    (Solid.prefix (d:=d+1) (A:=[l,m]) (B:=[n,r]) k) _ p q
  intro y
  change (hit l.2 y+(hit m.2 y+0))%2=0
  rw [t]
  omega

theorem ordered_four (k : Solid (d:=d+1) [l,m,n,r]) (e : EvenTails (d:=d) [l,m,n,r])
    (p : port l.1 none=true) (q : port m.1 none=true)
    (u : port n.1 none=true) (v : port r.1 none=true) (g : l.1=m.1) (y : Point d) :
    hit l.2 y+hit m.2 y+hit n.2 y+hit r.2 y≤2 := by
  have i : Solid [l.2,m.2] := by
    apply Solid.strip (s:=m.1)
    have a : Solid (d:=d+1) [(l.1,l.2),(m.1,m.2)] :=
      Solid.prefix (d:=d+1) (A:=[l,m]) (B:=[n,r]) k
    rw [g] at a
    exact a
  have a : List.Perm [l,m,n,r] [l,n,m,r] := (List.Perm.swap _ _ _).cons _
  have b : List.Perm [l,m,n,r] [l,r,n,m] :=
    a.trans ((((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)).cons _)
  have c : List.Perm [l,m,n,r] [m,l,n,r] := .swap _ _ _
  have d : List.Perm [m,l,n,r] [m,n,l,r] := (List.Perm.swap _ _ _).cons _
  have f : List.Perm [m,l,n,r] [m,r,n,l] :=
    d.trans ((((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)).cons _)
  have s : Separate [l.2,m.2] [n.2,r.2] := by
    intro w h x j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h j
    rcases h with rfl|rfl <;> rcases j with rfl|rfl
    · exact twins_neq (k.perm a) p u
    · exact twins_neq (k.perm b) p v
    · exact twins_neq (k.perm (c.trans d)) q u
    · exact twins_neq (k.perm (c.trans f)) q v
  have h (z) : tally [l.2,m.2] z%2=tally [n.2,r.2] z%2 := by
    have t : (hit l.2 z+(hit m.2 z+(hit n.2 z+(hit r.2 z+0))))%2=0 := e z
    change (hit l.2 z+(hit m.2 z+0))%2=(hit n.2 z+(hit r.2 z+0))%2
    omega
  have w := no_four i s h y
  have t := h y
  change hit l.2 y+(hit m.2 y+0)=2 → hit n.2 y+(hit r.2 y+0)=0 at w
  change (hit l.2 y+(hit m.2 y+0))%2=(hit n.2 y+(hit r.2 y+0))%2 at t
  have := hit_small l.2 y
  have := hit_small m.2 y
  have := hit_small n.2 y
  have := hit_small r.2 y
  omega

end Ternary.Oriolefinch
