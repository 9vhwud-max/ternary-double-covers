import Ternary.PeakReserve

/-! An affine distance bound for any common set of pair positions.
Letters on singleton axes may vary arbitrarily between boxes. -/
namespace Ternary.Peak
open Lower Chart DawnMix CometCore HaloAxis
set_option maxHeartbeats 3000000
variable {d : Nat}

/-- Common pair support, not a common choice of sides. -/
def Uniform (A : List (Box d)) :=
  ∀ i, (∀ b ∈ A, ∃ v, axis b i=.omitOne v) ∨ (∀ b ∈ A, ∃ v, axis b i=.one v)

theorem uniform {A : List (Box (d+1))}
    (f : ∀ i, total A (flag i)=0 ∨ total A (flag i)=A.length) : Uniform A := by
  intro i
  rcases f i with u|u
  · exact Or.inl (Mint.pairs u)
  have e := List.length_filter_eq_length_iff.mp ((OpalMerge.selected A i).1.trans u)
  exact Or.inr (fun b m => OpalMerge.singleton _ (of_decide_eq_true (e b m)))

theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,t⟩ := ih i j
        exact ⟨k.succ,fun b => t b.2⟩

theorem child {A : List (Box (d+1))} (a : Uniform A) (i : Fin (d+1)) (v : Fin 3) :
    Uniform (restrictList A i v) := by
  intro j
  obtain ⟨k,t⟩ := lift i j
  rcases a k with p|p
  · left;intro b m
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    rw [t];exact p c (List.mem_filter.mp h).1
  right;intro b m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  rw [t];exact p c (List.mem_filter.mp h).1

theorem flagged {A : List (Box (d+1))} {i : Fin (d+1)}
    (s : ∀ b ∈ A, ∃ v, axis b i=.one v) : total A (flag i)=A.length := by
  rw [←(OpalMerge.selected A i).1]
  apply List.length_filter_eq_length_iff.mpr; intro b m
  obtain ⟨v,e⟩ := s b m
  rw [flag,e,(by decide : ∀ w, size (.one w)=1) v]
  rfl

theorem hitExtend (x : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit x (extendAt p i v) = (axis x i).hit v * hit (shrink x i) p := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
        (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
      rw [ih, Nat.mul_left_comm]

theorem affine {A : List (Box d)} (p : Twice A) (a : Uniform A) :
    48*CometCore.weight A ≤ 2^d*((39+A.length)*A.length) := by
  induction d with
  | zero =>
    have t := LimeChecker.bound (A:=A) (fun x => by have := p x;omega) (fun i => Fin.elim0 i)
    rw [Nat.pow_zero,Nat.one_mul,Nat.add_mul];omega
  | succ n ih =>
    by_cases q : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v
    · have e := NovaPoint.estimate (A:=A) (fun x => by have := p x;omega) q
      have r := NovaPoint.joint p q
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm (2^(n+1)) 39]
      rw [Nat.mul_assoc 23] at e
      omega
    obtain ⟨i,u⟩ : ∃ i, ∀ b ∈ A, ∃ v, axis b i=.one v := by
      apply Classical.byContradiction;intro no
      exact q fun i => (a i).resolve_right (fun v => no ⟨i,v⟩)
    have k (j) : 48*CometCore.weight (restrictList A i j) ≤
        2^n*(39+A.length)*lengths A i j := by
      have b : Twice (restrictList A i j) := by
        intro t
        have w : tally (restrictList A i j) t = tally A (extendAt t i j) := by
          change total (restrictList A i j) (fun b => hit b t) =
            total A (fun b => hit b (extendAt t i j))
          rw [restrict_total]
          apply congrArg (total A)
          funext c
          rw [hitExtend]
        rw [w];exact p _
      rw [Nat.mul_assoc]
      exact Nat.le_trans (ih b (child a i j)) (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (capFace A i j) 39)))
    have e : sum3 (lengths A i) = A.length := by
      have := axisLengths A i
      rw [flagged u] at this;omega
    have z := congrArg (fun x => 2^n*(39+A.length)*x) e
    simp only [sum3,Nat.mul_add _ (lengths _ _ _ + _) _,Nat.mul_add _ (lengths _ _ _) _] at z
    have t := LimeCore.twiceStar p i
    have h := LimeHue.splitWeight A i
    simp only [KiteFace.star,sum3] at h
    have := k 0;have := k 1;have := k 2
    rw [Nat.pow_succ,Nat.mul_right_comm,←Nat.mul_assoc (2^n) (39+A.length) A.length]
    omega

end Ternary.Peak
