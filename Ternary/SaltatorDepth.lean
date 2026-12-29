import Ternary.StoneturnerRecur

/-! A directed depth counts the pair sides fixed in the intersection. -/
namespace Ternary.Saltator
open Lower Chart
set_option maxHeartbeats 3870000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup Stoneturner
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def common : {n : Nat} → Box n → Box n → Nat
  | 0,_,_ => 0
  | _+1,(s,b),(t,c) => samePair s t+common b c

def depth : {n : Nat} → Box n → Box n → Nat
  | 0,_,_ => 0
  | _+1,(s,b),(t,c) => drop s t+depth b c

theorem same_side (s t : Side) : samePair s t=samePair t s := by
  by_cases a : s=t
  · subst t;rfl
  simp [samePair,a,Ne.symm a]

theorem symmetric (b c : Box d) : common b c=common c b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [common,common,ih b c,same_side s t]

theorem depth_sum (b c : Box d) : common b c+depth b c=pairs b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    have e : pairs (d:=d+1) (s,b)=pairs b+isPair s := by cases s <;> rfl
    have := (column s t).2.1
    have := ih b c
    rw [common,depth,e]
    omega

theorem meet_head {s t : Side} (p : live (d:=d+1) (s,b) (t,c)) :
    Hits s t ∧ live b c := by
  obtain ⟨⟨j,y⟩,q⟩ := p
  rw [Forktail.product] at q
  exact ⟨⟨j,fun r => q (by unfold Forktail.cell;rw [r,Nat.zero_mul])⟩,
    y,fun r => q (by rw [r,Nat.mul_zero])⟩

end Ternary.Saltator
