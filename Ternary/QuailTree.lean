import Ternary.JointCounts

/-! An exact 42-box cover on the three intersecting lines left by five omission words. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

private def digit (n : Nat) : Side :=
  if h : n < 3 then .one ⟨n,h⟩ else .omitOne ⟨n%3,by omega⟩

def decode (n : Nat) : Box 5 :=
  (digit (n/10000), digit (n/1000%10), digit (n/100%10),
   digit (n/10%10), digit (n%10), ())

def tree : List (Box 5) :=
  [33300,33303,33330,33333,33400,33403,33430,33433,34500,
   34503,34530,34533,45500,45503,45530,45533,55500,55503,
   55530,55533,40230,50230,30240,30250,30233,30243,30253,
   2303,2403,2504,2505,2533,2534,2535,3200,4200,
   5200,3234,3235,5243,5253,4233].map decode

private def atLine (a b : Fin 3) : Prop :=
  ∀ c d e : Fin 3, tally tree (a,b,c,d,e,())=2

private theorem row0 : atLine 0 0 := by unfold atLine; decide +kernel

private theorem row1 : atLine 1 0 := by unfold atLine; decide +kernel

private theorem row2 : atLine 2 0 := by unfold atLine; decide +kernel

private theorem row3 : atLine 0 1 := by unfold atLine; decide +kernel

private theorem row4 : atLine 1 1 := by unfold atLine; decide +kernel

private theorem row5 : atLine 2 1 := by unfold atLine; decide +kernel

private theorem row6 : atLine 0 2 := by unfold atLine; decide +kernel

private theorem row7 : atLine 1 2 := by unfold atLine; decide +kernel

private theorem row8 : atLine 2 2 := by unfold atLine; decide +kernel

theorem tree_double : Double tree := by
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

theorem tree_ranks : tree.length=42 ∧ C tree 0=0 ∧ C tree 1=3 ∧
    C tree 2=8 ∧ C tree 3=16 ∧ C tree 4=10 ∧ C tree 5=5 := by
  decide +kernel

end Ternary.Quail
