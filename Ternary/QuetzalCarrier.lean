import Ternary.QuetzalGate

/-! Simultaneous carriers for a pair of overlapping triangles. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {s : Bool} {p : Tile α}

def Third (L : List (Tile α)) (T : α → α → Bool) (a b c d e : α) (p : Tile α) :=
  ∃ w ∈ L, w ≠ fan T a b c ∧ w ≠ fan T a d e ∧ Meets w p

theorem Data.diff_fans (h : Data L T) (g : Bow T a b c d e) :
    fan T a b c ≠ fan T a d e := by
  intro q
  exact (fan_marks T a d e).out (Ne.symm (h.diff g.first.ab)) g.bd g.be
    ((congrFun q b).symm.trans (fan_marks T a b c).turn.dot)

theorem Data.not_ray (h : Data L T) (g : Tri T a b c) (i : α) :
    ray T i ≠ fan T a b c := by
  intro q
  have m := fan_marks T a b c
  by_cases n : i = a
  · subst i
    have v := m.turn.dot
    simp [← q, ray_at T (h.diff g.ab)] at v
  · have v := m.dot
    simp [← q, ray_at T n] at v

theorem Gate.ray (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e)
    {i : α} (r : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (ha : Allows (Peafowl.ray T i a) s)
    (hb : Allows (Peafowl.ray T i b) (bitB (T b d) (T b e)))
    (hc : Allows (Peafowl.ray T i c) (bitC (T d c) (T c e)))
    (hd : Allows (Peafowl.ray T i d) (bitD (T b d) (T d c)))
    (he : Allows (Peafowl.ray T i e) (bitE (T b e) (T c e))) : Third L T a b c d e p := by
  refine ⟨_,h.row i,h.not_ray g.first i,h.not_ray g.last i,
    Port.hits q ?_ ha hb hc hd he⟩
  rintro j ⟨f,k,l,m,n⟩
  have ne : i ≠ j := by
    intro u
    subst i
    rcases r with v|v|v|v|v <;> contradiction
  simp [ray_at T ne]

theorem Gate.cross (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e)
    (y : T b e = true) (z : T d c = true) : Third L T a b c d e p := by
  have t : Tri T a b e := ⟨g.first.ab,y,g.last.ca⟩
  have m := fan_marks T a b e
  refine ⟨_,h.corner t,?_,?_,?_⟩
  · intro u
    exact (fan_marks T a b c).out (h.diff g.last.ca) (Ne.symm g.be) (Ne.symm g.ce)
      ((congrFun u e).symm.trans m.turn.turn.dot)
  · intro u
    exact (fan_marks T a d e).out (Ne.symm (h.diff g.first.ab)) g.bd g.be
      ((congrFun u b).symm.trans m.turn.dot)
  apply Port.hits q (fun _ r => m.out r.1 r.2.1 r.2.2.2.2) (.inl m.dot) (.inl m.turn.dot)
  · right
    rw [h.prescribed t (h.corner t) m (h.diff g.first.ca)
      (Ne.symm (h.diff g.first.bc)) g.ce,h.rev g.first.ca,g.first.bc,z,h.skew (Ne.symm g.ce)]
    rfl
  · right
    rw [h.prescribed t (h.corner t) m (Ne.symm (h.diff g.last.ab)) (Ne.symm g.bd)
      (h.diff g.last.bc),g.last.ab,h.rev g.last.bc,z]
    rfl
  · exact .inl m.turn.turn.dot

end Ternary.Quetzal
