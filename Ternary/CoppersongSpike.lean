import Ternary.FinchletGap

/-! A binary partition with one distinguished pair position. -/
namespace Ternary.Coppersong
open Cycle Lift
set_option maxHeartbeats 6800000
set_option maxRecDepth 6806

open Rustywing Amberwing Waterdove
variable {d : Nat}

def spike (t : Side) : (d : Nat) → List (Box d)
  | 0 => []
  | d+1 => front (.one 0) (spike t d) ++ front t (solid (.one 0) d)

theorem size (t : Side) (d : Nat) : (spike t d).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [spike,List.length_append,len_front,len_front,len_solid,ih]

theorem bisect (d : Nat) (x : Point d) :
    tally (spike (.omitOne 0) d) x =
    tally (spike (.one 1) d) x + tally (spike (.one 2) d) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [spike,count_join,count_front,ih]
    have q : (Side.omitOne 0).hit x.1=(Side.one 1).hit x.1+(Side.one 2).hit x.1 := by
      rcases hues x.1 with r|r|r <;> rw [r] <;> decide
    rw [q,Nat.add_mul,Nat.mul_add]
    omega

theorem all_zero (d : Nat) :
    rows (solid (.one 0) d) = [List.replicate d (.one 0)] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have f : ∀ A : List (Box d), rows (front (.one 0) A) =
        (rows A).map (List.cons (.one 0)) := by
      intro A
      induction A with
      | nil => rfl
      | cons a A ia =>
        exact congrArg (List.cons (Side.one 0::unpack a)) ia
    rw [solid,f,ih,List.replicate_succ]
    rfl

theorem homogeneous (b : Tile) (d : Nat) :
    b = List.replicate d (.one 0) ↔ b.length=d ∧ b.count (.one 0)=d := by
  constructor
  · intro e
    subst b; simp
  rintro ⟨l,r⟩
  subst d
  have v := List.count_eq_length.mp r
  exact List.eq_replicate_of_mem (fun t k => (v t k).symm)

theorem zero_count (b : Tile) (d : Nat) :
    (rows (solid (.one 0) d)).count b =
      if b.length=d ∧ b.count (.one 0)=d then 1 else 0 := by
  rw [all_zero]
  by_cases h : b=List.replicate d (Side.one 0)
  · simp [h]
  have k := mt (homogeneous b d).mpr h
  rw [ite_eq_right k]
  exact List.count_eq_zero_of_not_mem (by simpa using h)

theorem two_counts {t : Side} (v : t≠.one 0) (b : Tile) :
    b.count (.one 0) + b.count t ≤ b.length := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons s b ih =>
    by_cases q : s=t
    · subst s
      simp [v]
      omega
    by_cases r : s=Side.one 0 <;> simp [q,r,Ne.symm v] <;> omega

end Ternary.Coppersong
