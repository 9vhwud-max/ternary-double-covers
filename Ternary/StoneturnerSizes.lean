import Ternary.StoneturnerLetters

/-! The relevant parity-one factors have size one. -/
namespace Ternary.Stoneturner
open Lower Chart
set_option maxHeartbeats 3860000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem one {n : Nat} {b : Box n} {x : Window n} (h : vol x b%2=1) :
    vol x b=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vol] at h ⊢
    rcases overlap_cases x.1 b.1 with e|e|e <;> rw [e] at h ⊢
    · omega
    · rw [Nat.one_mul] at h ⊢;exact ih h
    omega

theorem point {b c : Box d} (h : lit x b c=1) : trace x b c=1 := by
  have t : live b c := by
    apply Classical.byContradiction
    intro k
    rw [vanished k x] at h
    contradiction
  obtain ⟨a,g⟩ := meet t
  unfold lit at h
  simp only [trace,g,mass_hit] at h ⊢
  exact one h

theorem end_one (x : Window d) (b c : Box d) :
    endMark x b c=(if vol x b=1 ∧ trace x b c=1 then 1 else 0) := by
  have a : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have t : lit x b c=0 ∨ lit x b c=1 := by unfold lit;omega
  unfold endMark
  split
  · rename_i h
    simp [lit,oddHit,h.1,h.2]
  rename_i h
  rcases t with k|k
  · simp [k]
  rcases a with v|v
  · simp [v]
  exact False.elim (h ⟨one v,point k⟩)

theorem bright_one (x : Window d) (b c : Box d) :
    DawnCut.bright x b c=(if vol x b=1 ∧ vol x c=1 ∧ trace x b c=1 then 1 else 0) := by
  unfold DawnCut.bright
  split
  · rename_i h
    rw [one h.1,one h.2]
    by_cases v : lit x b c=1
    · simp [v,point v]
    have z : trace x b c≠1 := fun k => v (by rw [lit,k])
    simp [z]
    unfold lit at *
    omega
  rename_i h
  split
  · rename_i g
    simp [oddHit,g.1,g.2.1] at h
  rfl

end Ternary.Stoneturner
