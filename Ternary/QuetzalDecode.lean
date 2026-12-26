import Ternary.QuetzalCheck

/-! Decoding even within one five-set. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- The marked word determines its exact support, central vertex and endpoint.
    This holds even for two different triangle pairs on the same five axes. -/
theorem Data.decode (h : Data L T) (g : Bow T a b c d e)
    {a' b' c' d' e' : α} (j : Bow T a' b' c' d' e')
    {s t : Bool} (eq : witness T a b c d e s = witness T a' b' c' d' e' t) :
    Five a b c d e = Five a' b' c' d' e' ∧ a = a' ∧ s = t := by
  have same : Five a b c d e = Five a' b' c' d' e' := by
    by_cases u : Five a b c d e = Five a' b' c' d' e'
    · exact u
    · exact False.elim (h.disjoint g j u s t eq)
  have hp : [a,b,c,d,e].Perm [a',b',c',d',e'] := by
    apply (List.perm_ext_iff_of_nodup (h.five_nd g) (h.five_nd j)).mpr
    intro i
    have e0 := congrFun same i
    simpa [Five] using (iff_of_eq e0)
  let p := witness T a b c d e s
  have q : Gate T a b c d e s p := h.port g s
  have r : Gate T a' b' c' d' e' t p := by
    unfold p; rw [eq]; exact h.port j t
  have ct := code_perm T hp p
  rw [q.total h g,r.total h j] at ct
  have u := Nat.add_right_cancel ct
  have st : s = t := by cases s <;> cases t <;> simp_all
  refine ⟨same,?_,st⟩
  by_cases z : a = a'
  · exact z
  have ha : Five a' b' c' d' e' a := by rw [← same]; exact .inl rfl
  have hb : Five a b c d e a' := by rw [same]; exact .inl rfl
  have x := r.other h j ha z
  have y := q.other h g hb (Ne.symm z)
  have v := mark_perm T hp p
  rw [← v,(q.read h g).1] at x
  rw [v,(r.read h j).1] at y
  have k : (T a' a).toNat = (T a a').toNat := x.symm.trans (u.trans y)
  rw [h.skew z] at k
  cases q0 : T a' a <;> simp [q0] at k

end Ternary.Quetzal
