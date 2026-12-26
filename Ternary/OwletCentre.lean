import Ternary.OwletCollar

/-! Inside a nonempty star at least two neighbours must pay. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem weight_sum (m : Word Bool d) :
    sumI (fun i => if axis m i then 1 else 0) = pop m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [sumI,pop]
    change (if m.1 then 1 else 0) + sumI (fun i => if axis m.2 i then 1 else 0) = _
    rw [ih]
    cases m.1 <;> simp [Nat.add_comm]

theorem paying (k : 2 ≤ d) (h : Punctured L r) (a : Busy L r m) :
    2 ≤ deg (Paid L r) m := by
  obtain ⟨u,b⟩ := a
  have g : pop m ≤ deg (Paid L r) m := by
    rw [← weight_sum]
    apply sumI_mono
    intro i
    cases e : axis m i with
    | false => exact Nat.zero_le _
    | true =>
      rw [show flag (Paid L r (other m i)) = 1 from ite_eq_left (downward k h u e)]
      exact Nat.le_refl _
  obtain ⟨i,t⟩ := u
  have f := t.odd h
  have w := parity m i
  omega

theorem collar (k : 2 ≤ d) (h : Punctured L r) :
    Collar (Busy L r) (Paid L r) := by
  constructor
  · intro m a
    have := paying k h a
    omega
  intro v i j c a b
  by_cases p : i = j
  · rw [p,(toggle v j).2.1];exact c
  apply common (i:=j) (j:=i) k h _ _ (Ne.symm p)
  · rw [(toggle (other v i) j).2.1];exact a.1
  rw [swap_bits v i j,(toggle (other v j) i).2.1]
  exact b.1

/-- The number of active nonzero centres is at most the number
of paid vertices. -/
theorem center_bound (k : 2 ≤ d) (h : Punctured L r) :
    size (Busy L r) ≤ size (Paid L r) := collar_size (collar k h)

theorem only_zero (d : Nat) :
    maskSum d (fun m => flag (pop m = 0)) = 1 := by
  induction d with
  | zero => exact ite_eq_left (show pop (n:=0) () = 0 by rfl)
  | succ d ih =>
    rw [maskSum]
    change maskSum d (fun m => flag (pop m = 0)) +
      maskSum d (fun m => flag (pop m + 1 = 0)) = _
    have e (m : Word Bool d) : flag (pop m + 1 = 0) = 0 := ite_eq_right (by omega)
    simp only [ih,e,mask_zero,Nat.add_zero]

def Origin (L : List (Item d)) (r : Point d) :=
  ∃ m, pop m = 0 ∧ Center L r m

noncomputable def star (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  sumI (fun i => flag (Leaf L r (other m i) i))

theorem full_star (k : 2 ≤ d) (h : Punctured L r) (a : Center L r m) :
    star L r m + deg (Paid L r) m = d := by
  rw [star,deg,← sumI_add]
  have t (i) : flag (Leaf L r (other m i) i) + flag (Paid L r (other m i)) = 1 := by
    unfold flag
    rcases adjacent k h a i with e|e
    · rw [ite_eq_left e,ite_eq_right e.not_paid]
    have v : ¬Leaf L r (other m i) i := fun t => t.not_paid e
    rw [ite_eq_right v,ite_eq_left e]
  simp only [t,Lapwing.sumI_const,Nat.mul_one]

theorem empty_star (a : ¬Center L r m) : star L r m = 0 := by
  have e (i) : flag (Leaf L r (other m i) i) = 0 :=
    ite_eq_right (fun h => a ⟨i,h⟩)
  simp only [star,e,sumI_zero]

end Ternary.Owlet
