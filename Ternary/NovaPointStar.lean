import Ternary.NovaPointJoint

/-! Windows with at least two free coordinates require a mask mark
when every ordinary side is a pair. -/
namespace Ternary.NovaPoint
open Lower Chart CometCore DawnMix SupportCode Active
variable {d : Nat} {A M : List (Box d)}
set_option maxHeartbeats 2600000

private theorem multiple (x : Window d) (b : Box d) (p : ∀ i, ∃ v, axis b i=.omitOne v) :
    2^stars x ∣ vol x b := by
  induction d with
  | zero => exact Nat.dvd_refl _
  | succ d ih =>
    obtain ⟨v,r⟩ : ∃ v, b.1 = .omitOne v := p 0
    have q := ih x.2 b.2 (fun i => p i.succ)
    rw [vol,stars]
    split
    · next e =>
      have m : overlap none (.omitOne v) = 2 := by clear r;revert v;decide
      rw [e,r,m,Nat.pow_succ,Nat.mul_comm _ 2]
      exact Nat.mul_dvd_mul_left _ q
    exact Nat.dvd_mul_left_of_dvd q _

theorem silent (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v) (x : Window d)
    (s : 2 ≤ stars x) : bit A x=0 := by
  have q : 4 ∣ total A (vol x) := by
    induction A with
    | nil => exact Nat.dvd_zero _
    | cons b A ih =>
      have u := multiple x b (fun i => a i b List.mem_cons_self)
      exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 s) u)
        (ih (fun i c m => a i c (List.mem_cons_of_mem _ m)))
  unfold bit
  obtain ⟨k,e⟩ := q
  omega

private theorem unitCount (L : List (Box d)) (x : Window d) :
    (units L x).length = count L x := by
  have e {n : Nat} (x : Window n) (b : Box n) : vol x b=1 ↔ oddHit x b=1 := by
    unfold oddHit
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [vol]
      rcases overlap_cases x.1 b.1 with t|t|t <;> rw [t]
      · simp
      · rw [Nat.one_mul];exact ih x.2 b.2
      omega
  induction L with
  | nil => rfl
  | cons b L ih =>
    rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with z|z <;>
      simp [units,count,e,z,Nat.add_comm] at ih ⊢ <;> exact ih

theorem layers (h : Mixed A M) (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (F : Nat → Nat) (z : F 0=0) (u : F 1=0) :
    allWeight d F 0 ≤ total M (fun b => 2^pairs b*costWeight (d-pairs b) F 0) := by
  have t (x : Window d) : F (stars x) ≤ total (units M x) (fun _ => F (stars x)) := by
    rw [total_const,unitCount]
    by_cases l : 2 ≤ stars x
    · have k := Kite.parity h x
      rw [silent a x l] at k
      simpa using Nat.mul_le_mul_left (F (stars x)) (show 1 ≤ count M x by omega)
    rcases (show stars x=0 ∨ stars x=1 by omega) with m|m <;> simp [m,z,u]
  have w := census_mono 1 1 t
  rw [layer_total] at w
  exact Nat.le_trans w (Nat.le_of_eq (layer_units M (fun _ => F)))

end Ternary.NovaPoint
