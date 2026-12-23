import Ternary.RayOdd

/-! A rounded induction retaining pointwise multiplicity on the
three fixed children. The fourth child only has to be even. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}
open HaloLiftAxis Quartz
variable {M : List (Box d)}

theorem relaxed (p : FlareCut.Balanced A) (h : Fills A M) (k : Nat) :
    6*2^(k+1)*2^d ≤ 6*2^(k+1)*M.length+rate k A.length := by
  have z := census_mono 1 1 h
  rw [census_const,census_add,census_count,Nat.one_mul,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  have y := Nat.mul_le_mul_left (6*2^(k+1)) z
  have r := logarithmic p k
  unfold NovaCover.weight at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem limit (h : Twice A) (p : Pairs A) (g : Fills A M) (s : A.length=19) :
    2^d ≤ M.length+21 := by
  apply Nat.le_of_not_gt;intro bad
  have v := surplus (A:=A) (fun x => by have := h x;omega)
    (fun b m => (complete b).mpr (fun i => p i b m)) (by omega) g (by omega)
  rw [booked h p] at v
  have := odd h p s
  have w := Nat.mul_le_mul_left (2^d) (show M.length+22≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_comm _ 22] at w
  omega

theorem lift (p : Twice A) (q : Sparse A) (h : Fills A M) (size : A.length ≤ 19) :
    17*2^d ≤ 17*M.length+19*A.length := by
  induction d with
  | zero =>
    have u := relaxed (A:=A) (fun x => by have := p x;omega) h 0
    by_cases y : A.length=0
    · rw [y,show rate 0 0=0 by rfl] at u;omega
    omega
  | succ d ih =>
    have bal : FlareCut.Balanced A := fun x => by have := p x;omega
    by_cases y : A.length ≤ 18
    · exact Quartz.lift eighteenRule bal q h y
    by_cases e : Pairs A
    · have := limit p e h (by omega);omega
    obtain ⟨i,v,z⟩ : ∃ i v, ∀ c ∈ A, axis c i ≠ .omitOne v := by
      apply Classical.byContradiction;intro no
      exact e fun i => (q i).resolve_right (fun ⟨v,g⟩ => no ⟨i,v,g⟩)
    have fixed (j) : 17*2^d ≤ 17*Peak.lengths M i j+19*Peak.lengths A i j := by
      refine ih (child p i j) (lowered q i ?_) ?_ (Nat.le_trans (Peak.capFace _ _ _) size)
      · intro b m
        obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
        exact ⟨c,(List.mem_filter.mp k).1,rfl⟩
      intro x
      rw [←NovaCover.fixedMark,←NovaCover.fixedCount]
      exact h _
    have free := singlesFill bal h i v z
    have even := LimeFree.evenSingles bal i
    have a := Peak.axisLengths A i
    have b := Peak.axisLengths M i
    have := fixed 0;have := fixed 1;have := fixed 2
    unfold sum3 at a b
    rw [Nat.pow_succ]
    by_cases f : total A (flag i) ≤ 18
    · have t := Quartz.lift eighteenRule even (singlesSparse q i) free (by rw [LimeProfile.singles];exact f)
      rw [LimeProfile.singles,LimeProfile.singles] at t;omega
    have := Peak.capAxis A i
    have k := relaxed even free 3
    rw [LimeProfile.singles,LimeProfile.singles,show total A (flag i)=19 by omega,
       show rate 3 19=2166 by rfl] at k
    omega

end Ternary.Ray
