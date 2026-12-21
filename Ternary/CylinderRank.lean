import Ternary.CylinderStep

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

private theorem from_zero (cov : Double L) {j : Fin (d+1)} :
    ¬ changes (extend L) 0 j := by
  rintro ⟨c,_,e,_⟩
  rw [head_clear cov] at e
  contradiction

private theorem tail_arrow (i j : Fin d) (p : changes (extend L) i.succ j.succ) :
    changes L i j := by
  obtain ⟨⟨a,c⟩,u,h,e⟩ := p
  change field (extend L) j.succ (a,put c i u) % 2 ≠ _ at e
  erw [tail_step,tail_step] at e
  exact ⟨c,u,(tail_step L i a c).symm.trans h,e⟩

private theorem tail_path (cov : Double L) (i j : Fin d)
    (p : Path (extend L) i.succ j.succ) : Path L i j := by
  suffices a : ∀ t, Path (extend L) i.succ t → ∀ k : Fin d, t = k.succ → Path L i k from
    a _ p j rfl
  intro t h
  induction h with
  | nil =>
    intro k e; have := Fin.succ_inj.mp e; subst k; exact .nil _
  | @step u v _ f ih =>
    intro k e; subst v
    cases u using Fin.cases with
    | zero => exact False.elim (from_zero cov f)
    | succ s => exact .step (ih s rfl) (tail_arrow s k f)

theorem five_step (cov : Double L) (w : Five L) : Five (extend L) := by
  have stays (j : Fin (d+1)) (g : Path (extend L) 0 j) : j = 0 := by
    induction g with
    | nil => rfl
    | step _ a ih => rw [ih] at a; exact False.elim (from_zero cov a)
  intro i
  cases i using Fin.cases with
  | zero =>
    have h (j : Fin (d+1)) : component (extend L) 0 j ≤ if j=0 then 1 else 0 := by
      unfold component; split
      · rename_i v; rw [ite_eq_left (stays j v.1)]; decide
      exact Nat.zero_le _
    have := sumI_mono h; rw [sumI_delta] at this; omega
  | succ t =>
    have z : component (extend L) t.succ 0 = 0 :=
      ite_eq_right (fun p => Fin.succ_ne_zero t (stays _ p.2))
    change component (extend L) t.succ 0 +
      sumI (fun j : Fin d => component (extend L) t.succ j.succ) ≤ 5
    rw [z,Nat.zero_add]
    apply Nat.le_trans _ (w t)
    apply sumI_mono; intro j
    unfold component; split
    · rename_i h; rw [ite_eq_left ⟨tail_path cov t j h.1,tail_path cov j t h.2⟩]; decide
    exact Nat.zero_le _

def tower : (r : Nat) → List (Box (5+r))
  | 0 => Wheel.cover
  | r+1 => extend (tower r)

theorem cover (r : Nat) : Double (tower r) := by
  induction r with
  | zero => exact Wheel.exact_two
  | succ r ih => exact exact_step ih

theorem five (r : Nat) : Five (tower r) := by
  induction r with
  | zero => exact Wheel.five
  | succ r ih => exact five_step (cover r) ih

theorem boxes (r : Nat) : (tower r).length = 269 * 2^r := by
  induction r with
  | zero => exact Wheel.size
  | succ r ih =>
    change (extend (tower r)).length = _
    rw [size,ih,Nat.pow_succ]; ac_rfl

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
