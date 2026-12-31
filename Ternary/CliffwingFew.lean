import Ternary.CliffwingEdges

/-! Four projected pairs guarantee the matrix test. -/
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

def Few (P : Family d) (i j : Fin d) :=
  ∃ L : List Edge, L.length≤4 ∧
    ∀ b, P b → (tag (coord b i),tag (coord b j)) ∈ L

theorem test {P : Family d} {i j : Fin d}
    (u : Full P i) (v : Full P j) (q : Few P i j) : MatrixAt P i j := by
  obtain ⟨L,n,t⟩ := q
  have e (a : Hue) : ∃ x, (a,x) ∈ L := by
    obtain ⟨b,h,rfl⟩ := u a
    exact ⟨_,t b h⟩
  obtain ⟨x,X⟩ := e 0
  obtain ⟨y,Y⟩ := e 1
  obtain ⟨z,Z⟩ := e 2
  obtain ⟨a,b,h⟩ := reduce L n x y z X Y Z
  have f : ∀ m : Hue, m=x ∨ m=y ∨ m=z ∨ m=b := by
    intro m
    obtain ⟨c,k,rfl⟩ := v m
    have l := h _ (t _ k)
    simp only [Prod.mk.injEq] at l
    grind
  obtain ⟨p,r,k⟩ := Limetail.inject x y z a b f
  apply witness p r
  intro c j
  have l := h _ (t _ j)
  simp only [Prod.mk.injEq] at l
  unfold works at k
  grind

theorem local_test {P : Family d}
    (q : ∀ i j, i<j → Full P i → Full P j → Few P i j) : Local P :=
  fun i j e u v => test u v (q i j e u v)

theorem four {L : List (Box d)} (h : Double L)
    (q : ∀ i j : Fin d, i<j → Few (fun b => b∈L) i j) :
    2^d < L.length :=
  Leafjay.double (local_test (fun i j e _ _ => q i j e)) h

end Ternary.Cliffwing
