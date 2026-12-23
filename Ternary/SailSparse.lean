import Ternary.SailLimit

/-! Any first sparse counterexample needs twenty-two occurrences.
There is no cardinality restriction on the masks. -/
namespace Ternary.Sail
open Lower Chart DawnMix HaloAxis HaloLiftAxis Active CometInd SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {r : Nat}

open Peak

theorem sparseAxis {A M : List (Box (d+1))} (h : Mixed A M)
    (sp : Sparse A) (i : Fin (d+1)) (nz : 0 < total A (flag i))
    (s : total A (flag i) ≤ 21) :
    17*2^d ≤ 17*total M (flag i)+19*total A (flag i) := by
  obtain ⟨v,z⟩ : ∃ v, ∀ c ∈ A, axis c i ≠ .omitOne v := by
    rcases sp i with p|k
    · have e : total A (flag i) ≤ total A (fun _=>0) := by
        apply total_le;intro b m
        obtain ⟨j,l⟩ := p _ m
        rw [flag,l];exact (by decide : ∀ t, 2-size (.omitOne t) ≤ 0) j
      simp only [total_const,Nat.zero_mul] at e;omega
    exact k
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have l := Sail.lift (LimeFree.evenSingles p i) (singlesSparse sp i)
      (singlesFill p (fills h) i v z) (by rw [LimeProfile.singles];exact s) (free (one h) i)
  rw [LimeProfile.singles,LimeProfile.singles] at l
  exact l

theorem buckle {A M : List (Box (d+1))} (h : Mixed A M) (sp : Sparse A)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1))
    (lo : ∀ j, 2^d+levy 15 (lengths A i j) ≤ lengths A i j+lengths M i j)
    (nz : 0 < total A (flag i)) (s : total A (flag i) ≤ 21) :
    17 ≤ total A (flag i) ∧ fees 15 (lengths A i)=0 ∧
      total A (flag i)+32 ≤ 2*A.length := by
  have := capAxis A i
  have r := reserve h i 15 1 (by omega) (by omega) (by omega) lo
  have t := sparseAxis h sp i nz s
  have y : fees 15 (lengths A i)=0 := by omega
  refine ⟨by omega,y,?_⟩
  have a := axisLengths A i
  simp only [fees,sum3] at y a
  have b (j : Fin 3) (p : levy 15 (lengths A i j)=0) :
      lengths A i j=0 ∨ 16 ≤ lengths A i j := by
    unfold levy at p;split at p <;> omega
  have := b 0 (by omega);have := b 1 (by omega);have := b 2 (by omega)
  unfold extraFace at y;split at y <;> omega

theorem sparseFloor (h : Mixed A M) (sp : Sparse A) (s : A.length ≤ 21) :
    2^d ≤ A.length+M.length := by
  induction d with
  | zero =>
    have k : total A (fun _ => 1)+2*total M (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k;omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    have y (i j) : 2^d+levy 15 (lengths A i j) ≤ lengths A i j+lengths M i j := by
      have e := sliceMixed h i j
      by_cases k : lengths A i j ≤ 15
      · exact strictFifteen _ _ _ e k
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      refine ih e (lowered sp i ?_) (Nat.le_trans (capFace _ _ _) s)
      intro b m
      obtain ⟨c,g,rfl⟩ := List.mem_map.mp m
      exact ⟨c,(List.mem_filter.mp g).1,rfl⟩
    have all (i) : total A (flag i)=0 := by
      by_cases u : total A (flag i)=0
      · exact u
      have := buckle h sp bad i (y i) (by omega) (Nat.le_trans (capAxis _ _) s);omega
    have nz := Ray.twenty h bad
    have := Wall.barrier A M (by intro z;rw [z] at nz;contradiction)
      (fun b m => NovaChangeTwo.allPair b (fun i => Mint.pairs (all i) b m)) h
    omega

theorem throughTwenty : Mint.FloorThrough 20 := by
  intro D
  induction D with
  | zero =>
    intro L U h _
    have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k;omega
  | succ d ih =>
    intro L U h s
    apply Nat.le_of_not_gt;intro bad
    have sm : OpalMerge.Smaller L := fun B N p w => Ray.throughNineteen _ _ _ p (by omega)
    have y (i j) : 2^d+levy 15 (lengths L i j) ≤ lengths L i j+lengths U i j := by
      have e := sliceMixed h i j
      by_cases k : lengths L i j ≤ 15
      · exact strictFifteen _ _ _ e k
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      exact ih _ _ e (Nat.le_trans (capFace _ _ _) s)
    exact Nat.not_lt_of_ge (sparseFloor h (dense h sm s bad y).1 (by omega)) bad

end Ternary.Sail
