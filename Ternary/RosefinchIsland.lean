import Ternary.RosefinchNine

/-! Connected components and transitivity of isolation. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

/-- Connectivity of the intersection graph, phrased for occurrences. -/
def Whole (L : List (Box j)) :=
  ∀ C D : List (Box j), L.Perm (C++D) → C≠[] → D≠[] → ¬ Apart C D

def Island (L C : List (Box j)) :=
  C≠[] ∧ Whole C ∧ ∃ D, L.Perm (C++D) ∧ Apart C D

theorem perm_hit {C : List (Box j)} (p : L.Perm C) (x : Point j) :
    tally L x=tally C x := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [tally_head,tally_head,ih]
  | swap a d S => simp only [tally_head];omega
  | trans _ _ ih it => exact ih.trans it

theorem uni_left {C : List (Box j)} {Y : List (Box j)} (p : L.Perm (C++Y)) (h : Apart C Y)
    (a : ∀ D∈A, Island C D) : ∀ D∈A, Island L D := by
  intro D m
  obtain ⟨u,v,R,g,q⟩ := a _ m
  refine ⟨u,v,R++Y,p.trans (by rw [←List.append_assoc];exact g.append_right Y),?_⟩
  intro b hb c hc
  rcases List.mem_append.mp hc with hc|hc
  · exact q b hb c hc
  exact h b (g.mem_iff.mpr (List.mem_append_left R hb)) c hc

end Ternary.Rosefinch
