import Ternary.QuailTree

/-! The four-dimensional 21-box construction times the two-cell partition. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

def twist : List (Box 5) :=
  [53300,53303,53330,53333,54400,54403,54430,54433,45300,
   45303,45330,45333,35400,35403,35430,35433,44500,44503,
   44530,44533,33500,33503,33530,33533,1030,1033,1040,
   1043,1050,1053,10130,10133,10140,10143,10150,10153,
   22230,22233,22240,22243,22250,22253].map decode

private def atLine (a b : Fin 3) : Prop :=
  ∀ c d e : Fin 3, tally twist (a,b,c,d,e,())=2

private theorem row0 : atLine 0 0 := by unfold atLine; decide +kernel

private theorem row1 : atLine 1 0 := by unfold atLine; decide +kernel

private theorem row2 : atLine 2 0 := by unfold atLine; decide +kernel

private theorem row3 : atLine 0 1 := by unfold atLine; decide +kernel

private theorem row4 : atLine 1 1 := by unfold atLine; decide +kernel

private theorem row5 : atLine 2 1 := by unfold atLine; decide +kernel

private theorem row6 : atLine 0 2 := by unfold atLine; decide +kernel

private theorem row7 : atLine 1 2 := by unfold atLine; decide +kernel

private theorem row8 : atLine 2 2 := by unfold atLine; decide +kernel

theorem twist_double : Double twist := by
  intro x
  obtain ⟨a,b,c,d,e,_⟩ := x
  have ht : a=0 ∨ a=1 ∨ a=2 := by omega
  have hu : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl
  · exact row0 c d e
  · exact row3 c d e
  · exact row6 c d e
  · exact row1 c d e
  · exact row4 c d e
  · exact row7 c d e
  · exact row2 c d e
  · exact row5 c d e
  · exact row8 c d e

theorem twist_ranks : twist.length=42 ∧ C twist 0=0 ∧ C twist 1=9 ∧
    C twist 2=9 ∧ C twist 3=6 ∧ C twist 4=12 ∧ C twist 5=6 := by
  decide +kernel

end Ternary.Quail
