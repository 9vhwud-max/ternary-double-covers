import Ternary.JointCounts

/-! Two nested four-box crosses leave only a ternary line. -/
namespace Ternary.Linnet
open Lower Chart Joint
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

private def digit (n : Nat) : Side :=
  if h : n < 3 then .one ⟨n,h⟩ else .omitOne ⟨n%3,by omega⟩

private def decode (n : Nat) : Box 5 :=
  (digit (n/10000), digit (n/1000%10), digit (n/100%10),
   digit (n/10%10), digit (n%10), ())

/-- Digits 0,1,2 denote singletons and 3,4,5 the respective complements.
The initial cross is multiplied by an eight-box partition. -/
def sample : List (Box 5) :=
  [34000,34003,34030,34033,34300,34303,34330,34333,
   35000,35003,35030,35033,35300,35303,35330,35333,
   43000,43003,43030,43033,43300,43303,43330,43333,
   53000,53003,53030,53033,53300,53303,53330,53333,
   340,343,350,353,430,433,530,533,3,4,5].map decode

private def atLine (a b : Fin 3) : Prop :=
  ∀ c d e : Fin 3, tally sample (a,b,c,d,e,())=2

private theorem row0 : atLine 0 0 := by unfold atLine; decide +kernel

private theorem row1 : atLine 1 0 := by unfold atLine; decide +kernel

private theorem row2 : atLine 2 0 := by unfold atLine; decide +kernel

private theorem row3 : atLine 0 1 := by unfold atLine; decide +kernel

private theorem row4 : atLine 1 1 := by unfold atLine; decide +kernel

private theorem row5 : atLine 2 1 := by unfold atLine; decide +kernel

private theorem row6 : atLine 0 2 := by unfold atLine; decide +kernel

private theorem row7 : atLine 1 2 := by unfold atLine; decide +kernel

private theorem row8 : atLine 2 2 := by unfold atLine; decide +kernel

theorem sample_double : Double sample := by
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

theorem sample_ranks : sample.length=43 ∧ C sample 0=0 ∧ C sample 1=3 ∧
    C sample 2=8 ∧ C sample 3=16 ∧ C sample 4=12 ∧ C sample 5=4 := by
  decide +kernel

end Ternary.Linnet
