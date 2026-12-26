import Ternary.AukFull

/-! Directed witnesses on actual letter sections. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k : Fin d} {x y z : Ink}

/-- An empty line in a letter grid, opened completely by one transverse move. -/
def Door (L : List (Box d)) (v : Window d) (j k : Fin d) :=
  (∃ y : Ink, axis v j=some y) ∧ (∃ z : Ink, axis v k=some z) ∧
  (∀ b : Ink, countAt L (child v j b)=0) ∧
  (∃ t : Ink, ∀ b : Ink, 0<countAt L (child (child v k t) j b))

def Spoke (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  (∃ x : Ink, axis v i=some x) ∧ (∃ a : Ink, 0<countAt L (child v i a)) ∧
  Door L v j k

theorem left_spoke (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    {a t : Ink} (p : half L c i j k x y t=1) (q : ∀ b, half L c i j k a b t=0)
    (r : ∀ b, half L c i j k a b z=1) : Spoke L (tile c i j k a y t) i j k := by
  obtain ⟨hi,hj,hk⟩ := read_tile ij ik jk c a y t
  refine ⟨⟨a,hi⟩,⟨x,?_⟩,⟨y,hj⟩,⟨t,hk⟩,?_,z,?_⟩
  · rw [tile_i,actual h,p]; decide
  · intro b; rw [tile_j ij,actual h,q,Nat.mul_zero]
  intro b; rw [tile_k ik jk,tile_j ij,actual h,r]; decide

theorem right_spoke (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    {b t : Ink} (p : half L c i j k x y t=1) (q : ∀ a, half L c i j k a b t=0)
    (r : ∀ a, half L c i j k a b z=1) : Spoke L (tile c i j k x b t) j i k := by
  obtain ⟨hi,hj,hk⟩ := read_tile ij ik jk c x b t
  refine ⟨⟨b,hj⟩,⟨y,?_⟩,⟨x,hi⟩,⟨t,hk⟩,?_,z,?_⟩
  · rw [tile_j ij,actual h,p]; decide
  · intro a; rw [tile_i,actual h,q,Nat.mul_zero]
  intro a; rw [tile_k ik jk,tile_i,actual h,r]; decide

end Ternary.Auk
