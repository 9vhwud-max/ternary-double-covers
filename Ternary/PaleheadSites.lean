import Ternary.ReedtailChains

/-! Addresses and the partial injective successor. -/
namespace Ternary.Palehead
open Cycle Lift
set_option maxHeartbeats 6360000
set_option maxRecDepth 6366

open Reedtail
variable {d : Nat}

abbrev Site (d : Nat) := List (Box d) × Nat

def origin : (n : Nat) → Box n
  | 0 => ()
  | n+1 => (.one 2, origin n)

def face (s : Site d) : Box d := s.1[s.2]?.getD (origin d)
def nextSite (s : Site d) : Site d := (s.1, s.2+1)
def gate (s : Site d) : Bool := decide (s.2+1 < s.1.length)

def cells (L : List (Box d)) : List (Site d) :=
  (List.range L.length).map (fun i => (L,i))

def sites (n : Nat) := (rows n).flatMap cells

theorem read_row (L : List (Box d)) : (cells L).map face = L := by
  unfold cells
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  simp [face,List.getElem?_eq_getElem hi]

theorem read_all (d : Nat) : (sites d).map face = (rows d).flatten := by
  simp only [sites, List.map_flatMap, read_row]
  induction rows d with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, ih, List.flatten_cons]

theorem tiles (x : Point d) : tally ((sites d).map face) x = 1 := by
  rw [read_all, covered]

theorem located {s : Site d} :
    s ∈ sites d ↔ s.1 ∈ rows d ∧ s.2 < s.1.length := by
  obtain ⟨L,i⟩ := s
  simp [sites, cells]

theorem valid_move {s : Site d} (u : s ∈ sites d) (h : gate s = true) :
    nextSite s ∈ sites d ∧ Fork (face s) (face (nextSite s)) := by
  obtain ⟨a,b⟩ := located.mp u
  have e := of_decide_eq_true h
  refine ⟨located.mpr ⟨a,e⟩, ?_⟩
  unfold face nextSite
  have k : s.2+1 < s.1.length := e
  have v := List.getElem?_eq_getElem b
  have w := List.getElem?_eq_getElem k
  simpa only [v,w,Option.getD_some] using row_links d s.1 a s.2 _ _ v w

theorem injective {s t : Site d} (e : nextSite s = nextSite t) : s=t := by
  simp [nextSite] at e
  exact Prod.ext e.1 e.2

end Ternary.Palehead
