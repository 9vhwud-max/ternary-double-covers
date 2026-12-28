import Ternary.ChoughLine

/-! One-occurrence inequality for the complementary singleton column. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- A missing side at s, a missing side at j and rank two
in a minimum plane on t. Count the parent just once. -/
def rearPair (s t j : I) (x : Box 6) :=
  if bit x s=0 ∧ bit x j=0 ∧ pairs x-bit x t=2 then 1 else 0

theorem reserve (f : Slot L false t j s u) :
    12≤total L (rearPair s t j) := by
  obtain ⟨a,b,c,g⟩ := f
  have y : cutFee L t u (rearPair s t j)=12 := by
    simp only [cutFee,rearPair,surface g.sep]
    exact g.cost (fun j s a b c => if s=0 ∧ j=0 ∧ j+s+a+b+c=2 then 1 else 0)
  rw [← y]; apply total_le
  intro x _
  rcases hit_cases x t u with e|e <;> unfold ht at e <;> simp [e]

theorem rank_two (x : Box 6) (s t j : I)
    (f : bit x s=1 → bit x t=bit x j) (k : pairs x=2)
    (cap : bit x s+bit x t+bit x j≤pairs x) :
    bar s 2 x + bar t 2 x + bar j 2 x + rearPair s t j x + rearPair s j t x
      ≤ 1-bit x s+1 := by
  rcases flag_alt x s with a|a <;> rcases flag_alt x t with b|b <;>
    rcases flag_alt x j with c|c <;> simp [bar,rearPair,k,a,b,c] <;> omega

theorem local_fee (x : Box 6) (s t j : I)
    (f : bit x s=1 → bit x t=bit x j)
    (cap : bit x s+bit x t+bit x j≤pairs x) :
    gap s 1 x+gap s 4 x+gap s 5 x+
    (bar s 2 x + bar t 2 x + bar j 2 x + rearPair s t j x + rearPair s j t x)
    ≤ 1-bit x s+(if pairs x=2 then 1 else 0) := by
  by_cases k : pairs x=2
  · have w := rank_two x s t j f k cap
    simpa [gap,k] using w
  by_cases r : pairs x=3
  · rcases flag_alt x s with a|a <;> rcases flag_alt x t with b|b <;>
      rcases flag_alt x j with c|c <;> simp [gap,bar,rearPair,r,a,b,c]
  have h (t j : I) : rearPair s t j x=0 := by
    have := bits x t; unfold rearPair; split <;> omega
  simp only [h,bar,k,false_and,ite_false,Nat.add_zero]
  unfold gap
  split <;> split <;> split <;> omega

end Ternary.Chough
