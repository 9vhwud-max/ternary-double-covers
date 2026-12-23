import Ternary.XylemLoop

/-! Thirty-three candidate orbits. This is a necessary list, not a
claim that all these tables can be realized. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def representatives : List P4 := [
  form 0 0 0 0 3 0 0 3 4 0 0 0 2 2 4 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 2 3 3 4,
  form 0 0 0 0 3 0 0 3 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 0 3 4 0 0 4 0 0 4 4,
  form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 2 5 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 3 4 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 3 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 0 4 4 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 3 0 4 1 4,
  form 0 0 0 0 3 0 3 0 4 0 0 3 0 5 0 4,
  form 0 0 0 0 3 0 3 0 4 0 0 4 0 4 0 4,
  form 0 0 0 0 3 0 0 3 0 3 3 0 0 0 5 5,
  form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5,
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
  form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4,
  form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4,
  form 2 0 0 0 0 0 0 4 4 0 0 2 2 2 2 4,
  form 2 0 0 0 0 0 0 3 0 3 4 0 0 0 5 5,
  form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5,
  form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5,
  form 2 0 0 0 2 0 0 2 0 2 3 0 0 2 4 5,
  form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6,
  form 2 0 0 0 8 0 0 0 0 0 0 0 0 0 6 6]

def orbit (B : P4) : List P4 := [
  B,
  form B.1.1.1.1 B.1.1.1.2 B.1.1.2.1 B.2.1.1.1 B.1.2.1.1 B.1.1.2.2 B.2.1.1.2 B.1.2.1.2 B.2.1.2.1 B.1.2.2.1 B.2.2.1.1 B.2.2.2.1 B.2.2.1.2 B.1.2.2.2 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.1.2 B.1.2.1.1 B.1.1.2.1 B.2.1.1.1 B.1.2.1.2 B.1.1.2.2 B.2.1.1.2 B.1.2.2.1 B.2.2.1.1 B.2.1.2.1 B.2.2.2.1 B.2.1.2.2 B.2.2.1.2 B.1.2.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.1.2 B.1.2.1.1 B.2.1.1.1 B.1.1.2.1 B.1.2.1.2 B.2.1.1.2 B.1.1.2.2 B.2.2.1.1 B.1.2.2.1 B.2.1.2.1 B.2.2.2.1 B.2.1.2.2 B.1.2.2.2 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.1.2 B.2.1.1.1 B.1.1.2.1 B.1.2.1.1 B.2.1.1.2 B.1.1.2.2 B.1.2.1.2 B.2.1.2.1 B.2.2.1.1 B.1.2.2.1 B.2.2.2.1 B.1.2.2.2 B.2.2.1.2 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.1.2 B.2.1.1.1 B.1.2.1.1 B.1.1.2.1 B.2.1.1.2 B.1.2.1.2 B.1.1.2.2 B.2.2.1.1 B.2.1.2.1 B.1.2.2.1 B.2.2.2.1 B.1.2.2.2 B.2.1.2.2 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.1.1.1.2 B.1.2.1.1 B.2.1.1.1 B.1.1.2.2 B.1.2.2.1 B.2.1.2.1 B.1.2.1.2 B.2.1.1.2 B.2.2.1.1 B.2.2.1.2 B.2.2.2.1 B.2.1.2.2 B.1.2.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.1.1.1.2 B.2.1.1.1 B.1.2.1.1 B.1.1.2.2 B.2.1.2.1 B.1.2.2.1 B.2.1.1.2 B.1.2.1.2 B.2.2.1.1 B.2.2.1.2 B.2.2.2.1 B.1.2.2.2 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.1.2.1.1 B.1.1.1.2 B.2.1.1.1 B.1.2.2.1 B.1.1.2.2 B.2.1.2.1 B.1.2.1.2 B.2.2.1.1 B.2.1.1.2 B.2.2.1.2 B.2.1.2.2 B.2.2.2.1 B.1.2.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.1.2.1.1 B.2.1.1.1 B.1.1.1.2 B.1.2.2.1 B.2.1.2.1 B.1.1.2.2 B.2.2.1.1 B.1.2.1.2 B.2.1.1.2 B.2.2.1.2 B.2.1.2.2 B.1.2.2.2 B.2.2.2.1 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.2.1.1.1 B.1.1.1.2 B.1.2.1.1 B.2.1.2.1 B.1.1.2.2 B.1.2.2.1 B.2.1.1.2 B.2.2.1.1 B.1.2.1.2 B.2.2.1.2 B.1.2.2.2 B.2.2.2.1 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.1.2.1 B.2.1.1.1 B.1.2.1.1 B.1.1.1.2 B.2.1.2.1 B.1.2.2.1 B.1.1.2.2 B.2.2.1.1 B.2.1.1.2 B.1.2.1.2 B.2.2.1.2 B.1.2.2.2 B.2.1.2.2 B.2.2.2.1 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.1.1.1.2 B.1.1.2.1 B.2.1.1.1 B.1.2.1.2 B.1.2.2.1 B.2.2.1.1 B.1.1.2.2 B.2.1.1.2 B.2.1.2.1 B.2.1.2.2 B.2.2.2.1 B.2.2.1.2 B.1.2.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.1.1.1.2 B.2.1.1.1 B.1.1.2.1 B.1.2.1.2 B.2.2.1.1 B.1.2.2.1 B.2.1.1.2 B.1.1.2.2 B.2.1.2.1 B.2.1.2.2 B.2.2.2.1 B.1.2.2.2 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.1.1.2.1 B.1.1.1.2 B.2.1.1.1 B.1.2.2.1 B.1.2.1.2 B.2.2.1.1 B.1.1.2.2 B.2.1.2.1 B.2.1.1.2 B.2.1.2.2 B.2.2.1.2 B.2.2.2.1 B.1.2.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.1.1.2.1 B.2.1.1.1 B.1.1.1.2 B.1.2.2.1 B.2.2.1.1 B.1.2.1.2 B.2.1.2.1 B.1.1.2.2 B.2.1.1.2 B.2.1.2.2 B.2.2.1.2 B.1.2.2.2 B.2.2.2.1 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.2.1.1.1 B.1.1.1.2 B.1.1.2.1 B.2.2.1.1 B.1.2.1.2 B.1.2.2.1 B.2.1.1.2 B.2.1.2.1 B.1.1.2.2 B.2.1.2.2 B.1.2.2.2 B.2.2.2.1 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.1.2.1.1 B.2.1.1.1 B.1.1.2.1 B.1.1.1.2 B.2.2.1.1 B.1.2.2.1 B.1.2.1.2 B.2.1.2.1 B.2.1.1.2 B.1.1.2.2 B.2.1.2.2 B.1.2.2.2 B.2.2.1.2 B.2.2.2.1 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.1.1.2 B.1.1.2.1 B.1.2.1.1 B.2.1.1.2 B.2.1.2.1 B.2.2.1.1 B.1.1.2.2 B.1.2.1.2 B.1.2.2.1 B.1.2.2.2 B.2.2.2.1 B.2.2.1.2 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.1.1.2 B.1.2.1.1 B.1.1.2.1 B.2.1.1.2 B.2.2.1.1 B.2.1.2.1 B.1.2.1.2 B.1.1.2.2 B.1.2.2.1 B.1.2.2.2 B.2.2.2.1 B.2.1.2.2 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.1.2.1 B.1.1.1.2 B.1.2.1.1 B.2.1.2.1 B.2.1.1.2 B.2.2.1.1 B.1.1.2.2 B.1.2.2.1 B.1.2.1.2 B.1.2.2.2 B.2.2.1.2 B.2.2.2.1 B.2.1.2.2 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.1.2.1 B.1.2.1.1 B.1.1.1.2 B.2.1.2.1 B.2.2.1.1 B.2.1.1.2 B.1.2.2.1 B.1.1.2.2 B.1.2.1.2 B.1.2.2.2 B.2.2.1.2 B.2.1.2.2 B.2.2.2.1 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.2.1.1 B.1.1.1.2 B.1.1.2.1 B.2.2.1.1 B.2.1.1.2 B.2.1.2.1 B.1.2.1.2 B.1.2.2.1 B.1.1.2.2 B.1.2.2.2 B.2.1.2.2 B.2.2.2.1 B.2.2.1.2 B.2.2.2.2,
  form B.1.1.1.1 B.2.1.1.1 B.1.2.1.1 B.1.1.2.1 B.1.1.1.2 B.2.2.1.1 B.2.1.2.1 B.2.1.1.2 B.1.2.2.1 B.1.2.1.2 B.1.1.2.2 B.1.2.2.2 B.2.1.2.2 B.2.2.1.2 B.2.2.2.1 B.2.2.2.2]

def candidates := representatives.flatMap orbit

theorem count : representatives.length = 33 := by rfl

private theorem via {x u : P4} (i j : Nat) (hx : representatives[i]? = some x)
    (hu : (orbit x)[j]? = some u) : u ∈ candidates :=
  List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? hx,List.mem_of_getElem? hu⟩

theorem listed {u : P4} (h : u ∈ shortlist) : u ∈ candidates := by
  simp only [shortlist,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 4 0 0 0 2 2 4 4) 0 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 4 0 0 0 2 3 3 4) 1 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 4 0 0 0 2 3 3 4) 1 2 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 4 0 0 0 4 4 0 4) 2 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 4 0 0 4 0 0 4 4) 3 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 4 3 0 0 0 2 2 4 4) 4 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 0 2 5 1 4) 5 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 0 3 4 1 4) 6 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 0 3 5 0 4) 7 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 0 4 4 0 4) 8 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 3 0 4 1 4) 9 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 3 0 5 0 4) 10 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 0 4 0 4 0 4) 11 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 0 3 3 0 0 0 5 5) 12 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5) 13 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5) 13 2 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 0 3 0 3 3 0 0 1 4 5) 13 12 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 3 0 3 0 0 5 0 5) 14 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 0 2 0 0 5 0 5) 15 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 0 4 2 0 2 0 3 0 5) 16 0 rfl rfl
  · exact via (x:=form 0 0 0 0 3 0 3 2 4 0 0 0 2 3 0 5) 17 0 rfl rfl
  · exact via (x:=form 0 0 0 2 3 4 0 0 0 0 0 4 5 0 0 4) 18 0 rfl rfl
  · exact via (x:=form 0 0 0 2 3 4 0 0 0 0 0 4 5 0 0 4) 18 6 rfl rfl
  · exact via (x:=form 0 0 0 2 3 4 0 0 0 0 2 3 3 0 0 5) 19 0 rfl rfl
  · exact via (x:=form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5) 20 0 rfl rfl
  · exact via (x:=form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5) 20 2 rfl rfl
  · exact via (x:=form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5) 20 12 rfl rfl
  · exact via (x:=form 0 0 0 0 9 0 0 0 0 0 0 0 0 0 8 5) 21 0 rfl rfl
  · exact via (x:=form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5) 22 0 rfl rfl
  · exact via (x:=form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5) 22 2 rfl rfl
  · exact via (x:=form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5) 22 12 rfl rfl
  · exact via (x:=form 0 0 0 0 9 0 0 0 2 0 0 0 0 0 5 6) 23 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4) 24 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4) 25 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 4 4 0 0 2 2 2 2 4) 26 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4) 25 7 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 5 0 0 0 4 4 0 4) 24 7 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 0 3 4 0 0 0 5 5) 27 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 0 3 4 0 0 1 4 5) 28 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5) 29 0 rfl rfl
  · exact via (x:=form 2 0 0 0 0 0 0 3 0 3 4 0 1 0 4 5) 29 6 rfl rfl
  · exact via (x:=form 2 0 0 0 2 0 0 2 0 2 3 0 0 2 4 5) 30 0 rfl rfl
  · exact via (x:=form 2 0 0 0 4 0 0 2 0 2 2 0 0 0 4 6) 31 0 rfl rfl
  · exact via (x:=form 2 0 0 0 8 0 0 0 0 0 0 0 0 0 6 6) 32 0 rfl rfl

theorem closed0 (B : P4) (h : swap0 B ∈ candidates) : B ∈ candidates := by
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨v,hv,?_⟩
  have hh : swap0 (swap0 B) ∈ orbit v := by
    have he (j : Nat) {u} (e : (orbit v)[j]? = some u) : u ∈ orbit v :=
      List.mem_of_getElem? e
    simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact he 6 rfl
    · rw [e]; exact he 7 rfl
    · rw [e]; exact he 12 rfl
    · rw [e]; exact he 13 rfl
    · rw [e]; exact he 18 rfl
    · rw [e]; exact he 19 rfl
    · rw [e]; exact he 0 rfl
    · rw [e]; exact he 1 rfl
    · rw [e]; exact he 14 rfl
    · rw [e]; exact he 15 rfl
    · rw [e]; exact he 20 rfl
    · rw [e]; exact he 21 rfl
    · rw [e]; exact he 2 rfl
    · rw [e]; exact he 3 rfl
    · rw [e]; exact he 8 rfl
    · rw [e]; exact he 9 rfl
    · rw [e]; exact he 22 rfl
    · rw [e]; exact he 23 rfl
    · rw [e]; exact he 4 rfl
    · rw [e]; exact he 5 rfl
    · rw [e]; exact he 10 rfl
    · rw [e]; exact he 11 rfl
    · rw [e]; exact he 16 rfl
    · rw [e]; exact he 17 rfl
  exact hh

theorem closed1 (B : P4) (h : swap1 B ∈ candidates) : B ∈ candidates := by
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨v,hv,?_⟩
  have hh : swap1 (swap1 B) ∈ orbit v := by
    have he (j : Nat) {u} (e : (orbit v)[j]? = some u) : u ∈ orbit v :=
      List.mem_of_getElem? e
    simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact he 2 rfl
    · rw [e]; exact he 4 rfl
    · rw [e]; exact he 0 rfl
    · rw [e]; exact he 5 rfl
    · rw [e]; exact he 1 rfl
    · rw [e]; exact he 3 rfl
    · rw [e]; exact he 8 rfl
    · rw [e]; exact he 10 rfl
    · rw [e]; exact he 6 rfl
    · rw [e]; exact he 11 rfl
    · rw [e]; exact he 7 rfl
    · rw [e]; exact he 9 rfl
    · rw [e]; exact he 14 rfl
    · rw [e]; exact he 16 rfl
    · rw [e]; exact he 12 rfl
    · rw [e]; exact he 17 rfl
    · rw [e]; exact he 13 rfl
    · rw [e]; exact he 15 rfl
    · rw [e]; exact he 20 rfl
    · rw [e]; exact he 22 rfl
    · rw [e]; exact he 18 rfl
    · rw [e]; exact he 23 rfl
    · rw [e]; exact he 19 rfl
    · rw [e]; exact he 21 rfl
  exact hh

theorem closed2 (B : P4) (h : swap2 B ∈ candidates) : B ∈ candidates := by
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨v,hv,?_⟩
  have hh : swap2 (swap2 B) ∈ orbit v := by
    have he (j : Nat) {u} (e : (orbit v)[j]? = some u) : u ∈ orbit v :=
      List.mem_of_getElem? e
    simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact he 1 rfl
    · rw [e]; exact he 0 rfl
    · rw [e]; exact he 3 rfl
    · rw [e]; exact he 2 rfl
    · rw [e]; exact he 5 rfl
    · rw [e]; exact he 4 rfl
    · rw [e]; exact he 7 rfl
    · rw [e]; exact he 6 rfl
    · rw [e]; exact he 9 rfl
    · rw [e]; exact he 8 rfl
    · rw [e]; exact he 11 rfl
    · rw [e]; exact he 10 rfl
    · rw [e]; exact he 13 rfl
    · rw [e]; exact he 12 rfl
    · rw [e]; exact he 15 rfl
    · rw [e]; exact he 14 rfl
    · rw [e]; exact he 17 rfl
    · rw [e]; exact he 16 rfl
    · rw [e]; exact he 19 rfl
    · rw [e]; exact he 18 rfl
    · rw [e]; exact he 21 rfl
    · rw [e]; exact he 20 rfl
    · rw [e]; exact he 23 rfl
    · rw [e]; exact he 22 rfl
  exact hh

end Ternary.Xylem
