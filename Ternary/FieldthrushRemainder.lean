import Ternary.CoppersongOrbit

/-! Subtraction of actual submultisets of native boxes. -/
namespace Ternary.Fieldthrush
open Cycle Lift
set_option maxHeartbeats 6810000
set_option maxRecDepth 6816

open Rustywing Emutail
variable {d : Nat}

theorem count_add (A B : List (Box d)) (b : Tile) :
    (rows (A++B)).count b = (rows A).count b + (rows B).count b := by
  simp only [rows,List.map_append,List.count_append]

theorem count_head (a : Box d) (A : List (Box d)) (b : Tile) :
    (rows (a::A)).count b = (rows A).count b + (if unpack a = b then 1 else 0) := by
  change (unpack a::rows A).count b = _
  rw [List.count_cons]
  simp only [beq_iff_eq]

theorem remainder (A B : List (Box d)) (u : ∀ b, (rows A).count b ≤ (rows B).count b) :
    ∃ R : List (Box d), ∀ b, (rows A).count b + (rows R).count b = (rows B).count b := by
  induction A generalizing B with
  | nil => exact ⟨B,by intro b; change 0+_=_; omega⟩
  | cons a A ih =>
    have k := u (unpack a)
    rw [count_head,ite_eq_left rfl] at k
    have q : unpack a ∈ rows B := List.count_pos_iff.mp (by omega)
    obtain ⟨y,m,n⟩ := List.mem_map.mp q
    obtain ⟨X,Y,e⟩ := List.mem_iff_append.mp m
    subst B
    have v (b : Tile) := u b
    simp only [count_add,count_head,n] at v
    have p : ∀ b, (rows A).count b ≤ (rows (X++Y)).count b := by
      intro b
      rw [count_add]
      have f := v b
      omega
    obtain ⟨R,l⟩ := ih (X++Y) p
    refine ⟨R,?_⟩
    intro b
    have z := l b
    rw [count_add] at z
    simp only [count_add,count_head,n]
    omega

theorem same_tally {A B : List (Box d)} (e : (rows A).Perm (rows B)) (x : Point d) :
    tally A x = tally B x := by
  have u := perm_sum (unpack x) e
  simp only [sumAt,rows,List.map_map,Function.comp_def,point] at u
  exact u

theorem invariant_add {A B : List (Box d)} (p : Symmetric (rows A)) (q : Symmetric (rows B)) :
    Symmetric (rows (A++B)) := by
  intro b c v
  rw [count_add,count_add,p b c v,q b c v]

end Ternary.Fieldthrush
