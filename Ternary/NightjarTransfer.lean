import Ternary.NightjarMask

/-! Shift each upper-vertex bill to its lower Hamming neighbour. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem toggle (m : Word Bool d) (i : Fin d) :
    axis (other m i) i = !axis m i ∧ other (other m i) i = m ∧
    pop (other m i) ≤ pop m + 1 ∧ (axis m i = false → pop (other m i) = pop m + 1) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      change (!m.1) = (!m.1) ∧ ((!(!m.1)),m.2) = (m.1,m.2) ∧
        (if !m.1 then pop m.2+1 else pop m.2) ≤ (if m.1 then pop m.2+1 else pop m.2)+1 ∧
        (m.1 = false → (if !m.1 then pop m.2+1 else pop m.2) =
          (if m.1 then pop m.2+1 else pop m.2)+1)
      cases m.1 <;> simp <;> omega
    | succ j =>
      have ⟨a,b,c,e⟩ := ih m.2 j
      change axis (other m.2 j) j = !axis m.2 j ∧ (m.1,other (other m.2 j) j) = (m.1,m.2) ∧
        @pop (d+1) (m.1,other m.2 j) ≤ @pop (d+1) (m.1,m.2) + 1 ∧
        (axis m.2 j = false → @pop (d+1) (m.1,other m.2 j) = @pop (d+1) (m.1,m.2)+1)
      simp only [a,b,true_and,pop]
      cases m.1 <;> simp [c] <;> exact e

theorem missing (m : Word Bool d) :
    sumI (fun i => if axis m i then 0 else 1) + pop m = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    specialize ih m.2
    rw [sumI,pop]
    change (if m.1 then 0 else 1) +
      sumI (fun i => if axis m.2 i then 0 else 1) + _ = _
    cases m.1 <;> simp <;> omega

theorem next_sum (m : Word Bool d) (c : Nat) :
    sumI (fun i => if axis m i then 0 else c) = c*(d-pop m) := by
  have e (i) : (if axis m i then 0 else c) =
      c*(if axis m i then 0 else 1) := by cases axis m i <;> simp
  simp only [e,sumI_mul]
  rw [show d - pop m = sumI (fun i => if axis m i then 0 else 1) by
    have := missing m;omega]

theorem shift (w : Nat → Nat) (f : Word Bool d → Nat) :
    maskSum d (fun m => w (pop m) * toll f m) =
    maskSum d (fun m => w (pop m+1) * f m * (d-pop m)) := by
  have g (i : Fin d) :
      maskSum d (fun m => w (pop m) * (if axis m i then f (other m i) else 0)) =
      maskSum d (fun m => if axis m i then 0 else w (pop m+1) * f m) := by
    rw [← mirror (fun m => w (pop m) * (if axis m i then f (other m i) else 0)) i]
    apply congrArg (maskSum d)
    funext m
    have t := toggle m i
    rw [t.1,t.2.1]
    cases e : axis m i with
    | true => simp
    | false => simp [t.2.2.2 e]
  unfold toll
  simp only [← sumI_mul]
  rw [across]
  simp only [g]
  rw [← across (fun m i => if axis m i then 0 else w (pop m+1) * f m)]
  simp only [next_sum]

end Ternary.Nightjar
