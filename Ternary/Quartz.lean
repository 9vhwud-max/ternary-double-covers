import Ternary.QuartzAxis
import Ternary.QuartzTable

/-! An arbitrary-dimensional floor through eighteen occurrences.
Any remaining first shortfall through twenty must have at least
nineteen ordinary singleton sides on each non-pair axis. -/
namespace Ternary.Quartz
open Lower Chart Active DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace Peak
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box (d+1))}

theorem dense (h : Mixed A M) (small : OpalMerge.Smaller A)
    (size : A.length ≤ 20) (bad : A.length+M.length < 2^(d+1))
    (lo : ∀ i j, 2^d + levy 15 (lengths A i j) ≤ lengths A i j+lengths M i j) :
    Sparse A ∧ (∀ i, total A (flag i)=0 ∨ 19 ≤ total A (flag i)) ∧
      ∃ i, 19 ≤ total A (flag i) := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have nz : 0 < A.length := by have := Peak.eighteen h bad;omega
  have room (i) := reserve h i 15 1 nz (by omega) (by omega) (lo i)
  have first (i) (u : total A (flag i)≠0) :
      18 ≤ total A (flag i) ∧ 1 ≤ fees 15 (lengths A i) := by
    have y := Mint.noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at y
    have := OpalMerge.notTwoOf h small (by omega) i
    obtain ⟨v,t,a⟩ := minimum A i
    exact screen _ _ _ _ size (by omega) t (axisLengths A i) a (pay h i (room i) v)
  have gap (i) (u : total A (flag i) ≠ 0) : ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v :=
    missingSide A i (by have := first i u;omega)
  have sp : Sparse A := fun i => by
    by_cases u : total A (flag i)=0
    · exact Or.inl (Mint.pairs u)
    exact Or.inr (gap i u)
  have next (i) : total A (flag i)=0 ∨ 19 ≤ total A (flag i) := by
    by_cases u : total A (flag i)=0
    · exact Or.inl u
    right
    apply Nat.le_of_not_gt;intro lt
    obtain ⟨v,z⟩ := gap i u
    have l := lift eighteenRule (LimeFree.evenSingles p i) (singlesSparse sp i)
      (singlesFill p (fills h) i v z) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,LimeProfile.singles] at l
    have := room i;have := first i u;omega
  refine ⟨sp,next,?_⟩
  apply Classical.byContradiction;intro no
  have all (i) := Mint.pairs ((next i).resolve_right (fun y => no ⟨i,y⟩))
  have := Wall.barrier A M (by intro z;rw [z] at nz;contradiction)
    (fun b m => NovaChangeTwo.allPair b (fun i => all i b m)) h
  omega

theorem throughEighteen : Mint.FloorThrough 18 := by
  intro D
  induction D with
  | zero =>
    intro L U h _
    have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k
    omega
  | succ d ih =>
    intro L U h s
    apply Nat.le_of_not_gt;intro bad
    have sm : OpalMerge.Smaller L :=
      fun B N p w => throughSeventeen _ _ _ p (by omega)
    have y (i j) : 2^d+levy 15 (lengths L i j) ≤ lengths L i j+lengths U i j := by
      have e := sliceMixed h i j
      by_cases k : lengths L i j ≤ 15
      · exact strictFifteen _ _ _ e k
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      exact ih _ _ e (Nat.le_trans (capFace _ _ _) s)
    obtain ⟨i,u⟩ := (dense h sm (by omega) bad y).2.2
    have := capAxis L i;omega

theorem nineteen {D : Nat} {L U : List (Box D)} (h : Mixed L U)
    (bad : L.length+U.length < 2^D) : 19 ≤ L.length := by
  apply Nat.le_of_not_gt;intro s
  exact Nat.not_lt_of_ge (throughEighteen D L U h (by omega)) bad

end Ternary.Quartz
