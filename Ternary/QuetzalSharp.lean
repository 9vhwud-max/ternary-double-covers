import Ternary.QuetzalExample

/-! Sharpness of the ten distinct witnesses. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem fifth (a b c d : Fin 5) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  revert a b c d
  decide +kernel

theorem sample_local : Local sample := by
  constructor
  · intro t
    cases t
    · exact .head _
    · exact .tail _ (.head _)
  · exact fun p => (sane_all p).1
  intro a b c d x
  rw [deck_count]
  apply (sane_all _).2.resolve_right
  intro v
  obtain ⟨i,f,g,j,k⟩ := fifth a b c d
  have bad : ¬ Four a b c d i := by simp [Four,On,f,g,j,k]
  exact v i (by simp [extend,bad])

theorem cycle_rows (i : Fin 5) : ray cyclic i ∈ sample := by
  have g := (pt_eta (ray cyclic i)).symm
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rw [g]
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp only [ray] <;> simp
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem sample_data : Data sample cyclic :=
  ⟨sample_local,cycle_rows,by decide⟩

theorem sample_ring : Ring cyclic 0 1 2 3 4 := by constructor <;> rfl

/-- All heavy points in this grid belong to the displayed list of length ten.
    The lower bound supplies ten different ones. -/
theorem sharp : Data sample cyclic ∧ Ring cyclic 0 1 2 3 4 ∧ excess.length = 10 ∧
    ∀ p, p ∈ excess ↔ 4 ≤ (sectionAt sample p).length := by
  refine ⟨sample_data,sample_ring,incidence.2,?_⟩
  intro p
  simp [excess,cells_all,depth_eq]

end Ternary.Quetzal
