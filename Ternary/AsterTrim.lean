import Ternary.AsterOrbit

/-! Ten exclusions from the preliminary list, including eight where
we need two different cuts of the same cover. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def catalogue : List P4 := [
  form 0 0 0 0 3 0 0 3 4 0 0 0 2 2 4 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 0 3 4 0 0 4 0 0 4 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 2 5 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 3 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 3 0 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 4 0 4 0 4,
  form 0 0 0 0 3 0 0 3 0 3 3 0 0 0 5 5,
  form 0 0 0 0 3 0 3 0 3 0 3 0 0 5 0 5,
  form 0 0 0 0 3 0 3 0 4 0 2 0 0 5 0 5,
  form 0 0 0 0 3 0 3 0 4 2 0 2 0 3 0 5,
  form 0 0 0 0 3 0 3 2 4 0 0 0 2 3 0 5,
  form 0 0 0 2 3 4 0 0 0 0 0 4 5 0 0 4,
  form 0 0 0 2 3 4 0 0 0 0 2 3 3 0 0 5,
  form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5,
  form 0 0 0 0 9 0 0 0 0 0 0 0 0 0 8 5,
  form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5,
  form 0 0 0 0 9 0 0 0 2 0 0 0 0 0 5 6,
  form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4,
  form 2 0 0 0 0 0 0 4 4 0 0 2 2 2 2 4,
  form 2 0 0 0 0 0 0 3 0 3 4 0 0 0 5 5,
  form 2 0 0 0 8 0 0 0 0 0 0 0 0 0 6 6]

theorem count : catalogue.length = 23 := rfl

private theorem miss2 (h : Occurs (form 0 0 0 0 3 0 0 3 4 0 0 0 2 3 3 4)) : False := by
  have q : Occurs (form 0 0 0 0 3 4 0 0 0 0 3 2 3 0 3 4) := h.turn0.turn1
  have e : coexist (form 0 0 0 0 3 4 0 0 0 0 3 2 3 0 3 4) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss5 (h : Occurs (form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4)) : False := by
  have q : Occurs (form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4) := h
  have e : basic (form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4) = false := by decide +kernel
  have := q.basic_ok (by decide)
  rw [e] at this
  contradiction

private theorem miss7 (h : Occurs (form 0 0 0 0 3 0 3 0 4 0 0 0 3 4 1 4)) : False := by
  have q : Occurs (form 0 0 3 0 0 0 0 4 0 0 3 3 1 0 4 4) := h.turn0.turn2.turn1
  have e : coexist (form 0 0 3 0 0 0 0 4 0 0 3 3 1 0 4 4) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss10 (h : Occurs (form 0 0 0 0 3 0 3 0 4 0 0 3 0 4 1 4)) : False := by
  have q : Occurs (form 0 0 3 0 0 0 0 3 0 0 4 3 1 0 4 4) := h.turn2.turn1
  have e : coexist (form 0 0 3 0 0 0 0 3 0 0 4 3 1 0 4 4) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss14 (h : Occurs (form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5)) : False := by
  have q : Occurs (form 0 0 0 0 3 0 0 3 0 3 3 0 1 0 4 5) := h.turn1
  have e : coexist (form 0 0 0 0 3 0 0 3 0 3 3 0 1 0 4 5) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss25 (h : Occurs (form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4)) : False := by
  have q : Occurs (form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4) := h
  have e : basic (form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4) = false := by decide +kernel
  have := q.basic_ok (by decide)
  rw [e] at this
  contradiction

private theorem miss29 (h : Occurs (form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5)) : False := by
  have q : Occurs (form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5) := h
  have e : coexist (form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss30 (h : Occurs (form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5)) : False := by
  have q : Occurs (form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5) := h
  have e : coexist (form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss31 (h : Occurs (form 2 0 0 0 2 0 0 2 0 2 3 0 0 2 4 5)) : False := by
  have q : Occurs (form 2 0 0 0 2 0 0 2 0 3 2 0 2 0 4 5) := h.turn1
  have e : coexist (form 2 0 0 0 2 0 0 2 0 3 2 0 2 0 4 5) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

private theorem miss32 (h : Occurs (form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6)) : False := by
  have q : Occurs (form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6) := h
  have e : coexist (form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6) = false := by decide +kernel
  have := q.link
  rw [e] at this
  contradiction

theorem trimmed {x : P4} (r : x ∈ Xylem.representatives) (h : Occurs x) : x ∈ catalogue := by
  have pick (k : Nat) {y : P4} (e : catalogue[k]? = some y) : y ∈ catalogue :=
    List.mem_of_getElem? e
  simp only [Xylem.representatives,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pick 0 rfl
  · exact False.elim (miss2 h)
  · exact pick 1 rfl
  · exact pick 2 rfl
  · exact False.elim (miss5 h)
  · exact pick 3 rfl
  · exact False.elim (miss7 h)
  · exact pick 4 rfl
  · exact pick 5 rfl
  · exact False.elim (miss10 h)
  · exact pick 6 rfl
  · exact pick 7 rfl
  · exact pick 8 rfl
  · exact False.elim (miss14 h)
  · exact pick 9 rfl
  · exact pick 10 rfl
  · exact pick 11 rfl
  · exact pick 12 rfl
  · exact pick 13 rfl
  · exact pick 14 rfl
  · exact pick 15 rfl
  · exact pick 16 rfl
  · exact pick 17 rfl
  · exact pick 18 rfl
  · exact False.elim (miss25 h)
  · exact pick 19 rfl
  · exact pick 20 rfl
  · exact pick 21 rfl
  · exact False.elim (miss29 h)
  · exact False.elim (miss30 h)
  · exact False.elim (miss31 h)
  · exact False.elim (miss32 h)
  · exact pick 22 rfl

def tables : List P4 := catalogue.flatMap orbit

theorem upper {L : List (Box 4)} (h : Double L) (m : L.length = 22) :
    table L ∈ tables := by
  obtain ⟨x,hx,link⟩ := List.mem_flatMap.mp (Xylem.near h m)
  have hit := trimmed hx ((transport link).mp ⟨L,h,m,rfl⟩)
  exact List.mem_flatMap.mpr ⟨x,hit,link⟩

end Ternary.Aster
