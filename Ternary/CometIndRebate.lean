import Ternary.CometIndCut

namespace Ternary.CometInd
open Active Active.Refine Lower Chart SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {x : Window d} {b c : Box d}

/-- Cut costs on both sides can be cancelled against already paid marks. -/
def rebate (p : Box d → Nat) (L : List (Box d)) (x : Window d) :=
  let R := duos L (repair p x)
  min (charge p L x) R + min (count L x - charge p L x) R

theorem localRebate (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) (x : Window d) :
    2 + 2*rebate p L x ≤ count L x + 2*duos L (repair p x) := by
  have := cutParity h p bit x
  have n : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  have e : charge p L x ≤ count L x := by
    apply total_le
    intro b _
    have y := Nat.mul_le_mul_right (oddHit x b) (bit b)
    simpa using y
  simp only [rebate]
  omega

theorem rebateBound (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) :
    2*4^d + 2*census 1 1 (rebate p L) ≤ 2^d*L.length + 2*(2^d*cost L p) := by
  have a := census_mono 1 1 (localRebate h p bit)
  rw [census_add,census_const,census_mul,census_add,census_count,census_mul,repaired] at a
  exact a

theorem sufficient (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1)
    (cheap : 2*(2^d*cost L p) ≤ 2^d*L.length + 2*census 1 1 (rebate p L)) :
    2^d ≤ L.length := by
  have := rebateBound h p bit
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

def triangleList : List (Box 1) := [(.omitOne 0,()),(.omitOne 1,()),(.omitOne 2,())]

theorem witnessRebate : Double triangleList ∧ triangleList.length=3 ∧
    cost triangleList (fun _ => 1) = 3 ∧ census 1 1 (rebate (fun _ => 1) triangleList) = 3 := by
  have m : census 1 1 (fun x => duos triangleList (repair (fun _ => 1) x)) = 6 := by decide +kernel
  rw [repaired] at m
  refine ⟨?_,rfl,by omega,by decide +kernel⟩
  intro y
  rcases (show y.1=0 ∨ y.1=1 ∨ y.1=2 by omega) with a|a|a <;> simp [tally,triangleList,hit,Side.hit,a] <;> rfl

end Ternary.CometInd
