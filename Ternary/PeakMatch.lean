import Ternary.PeakTable
import Ternary.PeakSupport

/-! Strict floor with one through fifteen ordinary occurrences;
the floor itself holds through seventeen in arbitrary dimension. -/
namespace Ternary.Peak
open Lower Chart DawnMix CometCore HaloAxis HaloLiftAxis KiteCore OpalMerge
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box (d+1))}

theorem triple (h : Mixed A M) (small : Smaller A) (bad : A.length+M.length ≤ 2^(d+1))
    (i : Fin (d+1)) (f : total A (flag i)=3) :
    3*MintChain.freeBill A i ≤ 2^d*A.length := by
  have p : ∀ t, tally A t % 2=0 := fun t => by have := h t;omega
  have o (v) : Opal.oddMass (bucket A i (.one v))=2^d :=
    Opal.one (threeOf h small bad i f v)
  have t : Opal.classes A i Side.one=3*2^d := by
    simp only [Opal.classes,sum3,o]
    omega
  have e := Opal.exactLoss A i
  rw [f] at e
  have u := OpalTriple.bound (LimeFree.evenSingles p i) (by rw [LimeProfile.singles,f])
  have a := (Opal.residues p i).1
  rw [t] at a
  omega

theorem impossible (h : Mixed A M) (small : Smaller A) (nz : 0 < A.length)
    {g : Nat} (bad : A.length+M.length+g ≤ 2^(d+1))
    (size : (A.length ≤ 15 ∧ g=0) ∨ (16 ≤ A.length ∧ A.length ≤ 17 ∧ g=1))
    (lo : ∀ i j, 2^d + levy 15 (lengths A i j) ≤ lengths A i j+lengths M i j) : False := by
  have p : ∀ t, tally A t % 2=0 := fun t => by have := h t;omega
  have weak : A.length+M.length ≤ 2^(d+1) := by omega
  have axes (i) (u : total A (flag i) ≠ 0) :
      total A (flag i)=A.length ∧
        2^(d+1)*((39+A.length)*A.length) < 48*CometCore.weight A := by
    have f := Mint.noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at f
    have := notTwoOf h small weak i
    have cap := capAxis A i
    have room := reserve h i 15 g nz bad (by omega) (lo i)
    obtain ⟨b,hb,l,q⟩ := adverse h i room (by omega)
    obtain ⟨r,t⟩ := freeDemand h i room
    have e (j) : lengths A i j ≤ A.length ∧ lengths A i j ≠ 1 ∧ (g=1 → lengths A i j ≠ 2) :=
      ⟨capFace A i j,Mint.noUnit (LimeProfile.fixed p i j),
        fun a => OpalShort.doubleOf h small (by omega) i j⟩
    have three (k : total A (flag i)=3) :
        3*(total A (flag i)+2*g+fees 15 (lengths A i)) ≤ A.length := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
      rw [Nat.mul_left_comm (2^d) 3]
      exact Nat.le_trans (Nat.mul_le_mul_left 3 r) (triple h small weak i k)
    obtain ⟨eq,_,w⟩ := sieve _ _ _ _ _ size (by omega) hb (axisLengths A i) l e three q
    have z := Nat.mul_lt_mul_of_pos_left w (Nat.two_pow_pos (d+1))
    rw [Nat.mul_left_comm (2^(d+1)) 48] at z
    exact ⟨eq,by omega⟩
  have a := uniform (A:=A) (fun i => by
    by_cases e : total A (flag i)=0
    · exact Or.inl e
    exact Or.inr (axes i e).1)
  have w := affine (EmberLift.twice h) a
  have zero (i) : total A (flag i)=0 :=
    Classical.byContradiction (fun no => Nat.not_lt_of_ge w (axes i no).2)
  have := Wall.barrier A M (by intro z;rw [z] at nz;contradiction)
    (fun b m => NovaChangeTwo.allPair b (fun i => Mint.pairs (zero i) b m)) h
  omega

theorem strictFifteen (D : Nat) : ∀ L U : List (Box D),
    Mixed L U → L.length ≤ 15 → 2^D + levy 15 L.length ≤ L.length+U.length := by
  induction D with
  | zero =>
    intro L U h _
    have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k
    unfold levy;split <;> omega
  | succ n ih =>
    intro L U h s
    have old := Opal.throughFifteen _ _ _ h s
    apply Nat.le_of_not_gt;intro bad
    unfold levy at bad
    split at bad
    · have sm : Smaller L := fun B N p k => Opal.throughFifteen _ _ _ p (by omega)
      refine impossible h sm (by omega) (g:=0) (by omega) (Or.inl ⟨s,rfl⟩) ?_
      intro i j
      exact ih _ _ (sliceMixed h i j) (Nat.le_trans (capFace _ _ _) s)
    omega

theorem next {n : Nat} (range : 15 ≤ n ∧ n ≤ 16)
    (prev : Mint.FloorThrough n) : Mint.FloorThrough (n+1) := by
  intro D
  induction D with
  | zero =>
    intro L U h s
    by_cases t : L.length≤n
    · exact prev _ _ _ h t
    omega
  | succ r ih =>
    intro L U h s
    by_cases t : L.length≤n
    · exact prev _ _ _ h t
    have sm : Smaller L := fun B N p k => prev _ _ _ p (by omega)
    apply Nat.le_of_not_gt;intro bad
    refine impossible h sm (by omega) (g:=1) (by omega) (Or.inr (by omega)) ?_
    intro i j
    have y := sliceMixed h i j
    by_cases e : lengths L i j ≤ 15
    · exact strictFifteen _ _ _ y e
    rw [levy,ite_eq_right (by omega),Nat.add_zero]
    exact ih _ _ y (Nat.le_trans (capFace _ _ _) s)

theorem throughSixteen : Mint.FloorThrough 16 :=
  next (n:=15) (by decide) Opal.throughFifteen

theorem throughSeventeen : Mint.FloorThrough 17 :=
  next (n:=16) (by decide) throughSixteen

theorem eighteen {D : Nat} {L U : List (Box D)} (h : Mixed L U)
    (bad : L.length+U.length < 2^D) : 18 ≤ L.length := by
  apply Nat.le_of_not_gt;intro s
  exact Nat.not_lt_of_ge (throughSeventeen D L U h (by omega)) bad

end Ternary.Peak
