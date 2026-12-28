import Ternary.BustardTriangle

/-! A full projection preserves the three source colours. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

theorem unretain {c : Box d} {v} (m : c∈crop (some v) L) :
    ∃ b∈L, b.2=c ∧ b.1.hit v=1 := by
  induction L with
  | nil => cases m
  | cons u L ih =>
    by_cases h : u.1.hit v=1
    · rw [crop,show_hit,ite_eq_left h] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,rfl,h⟩
      obtain ⟨b,l,z⟩ := ih m
      exact ⟨_,List.mem_cons_of_mem _ l,z⟩
    rw [crop,show_hit,ite_eq_right h] at m
    obtain ⟨b,l,z⟩ := ih m
    exact ⟨_,List.mem_cons_of_mem _ l,z⟩

theorem each_colour (h : Panel L) (t : Twice L)
    (s : ∀ v, ∃ c∈L, c.1.hit v=1) (q : DoubleSide L) (v : Fin 3) :
    ∃ c∈L, c.1=.omitOne v := by
  obtain ⟨b,m,_⟩ := s 0
  obtain ⟨a,k⟩ : ∃ a, b.1=.omitOne a := by
    have := q b m
    cases y : b.1 with
    | one i => simp [y,zed] at this
    | omitOne i => exact ⟨i,rfl⟩
  obtain ⟨c,l,g⟩ := s a
  have y : moves L := ⟨b,m,c,l,fun w => by rw [←w,k] at g;simp [Side.hit] at g⟩
  obtain ⟨z,e⟩ := make_star h t q y
  have j : firstBit (Row L) z=1 := by rw [←star_pair q];exact e
  obtain ⟨u,r,w,_⟩ := triple_star (even t) q j v
  exact ⟨u,r,w⟩

theorem visible_head {D : List (Box (d+2))} (p : Panel D) (t : Twice D)
    (h : Visible D 0 (0 : Fin (d+1)).succ) :
    broad D (0 : Fin (d+1)).succ 0 := by
  intro v s
  obtain ⟨y,i⟩ : ∃ y, s.hit y=0 := by
    cases s <;> rename_i a <;> revert a <;> decide
  have w : DoubleSide (Row D) := by
    intro u m
    obtain ⟨b,l,rfl⟩ := List.mem_map.mp m
    exact visible_pair p (reflect h) l
  have r (x) : ∃ c∈crop (some y) D, c.1.hit x=1 := by
    obtain ⟨u,m,a,b⟩ := h y x
    exact ⟨_,retain m a,b⟩
  obtain ⟨u,m,z⟩ := each_colour (panel_sub p (crop_row _ _)) (project_twice t y)
    r (row_pair w _) v
  obtain ⟨b,l,rfl,g⟩ := unretain m
  exact ⟨b,l,z,fun k => by change b.1=s at k;rw [k,i] at g;contradiction⟩

end Ternary.Bustard
