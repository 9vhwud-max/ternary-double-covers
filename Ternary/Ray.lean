import Ternary.RaySplit

/-! The mixed floor through nineteen occurrences in all dimensions. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}
open HaloLiftAxis Quartz
variable {M : List (Box d)}

open Peak

theorem throughNineteen : Mint.FloorThrough 19 := by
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
      fun B N p w => throughEighteen _ _ _ p (by omega)
    have y (i j) : 2^d+levy 15 (lengths L i j) ≤ lengths L i j+lengths U i j := by
      have e := sliceMixed h i j
      by_cases k : lengths L i j ≤ 15
      · exact strictFifteen _ _ _ e k
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      exact ih _ _ e (Nat.le_trans (capFace _ _ _) s)
    obtain ⟨sp,_,i,u⟩ := dense h sm (by omega) bad y
    have t := capAxis L i
    have room := reserve h i 15 1 (by omega) (by omega) (by omega) (y i)
    obtain ⟨v,b,c⟩ := minimum L i
    have k := screen _ _ _ _ (by omega) (by omega) b (axisLengths L i) c (pay h i room v)
    obtain ⟨j,a⟩ := common h i (by omega) (by omega) (by omega)
    have tw : Twice (singles L i) := by
      rw [identify i j (by omega) a];exact child (EmberLift.twice h) i j
    obtain ⟨w,z⟩ := missingSide L i (by omega)
    have p : FlareCut.Balanced L := fun x => by have := h x;omega
    have r := Ray.lift tw (singlesSparse sp i) (singlesFill p (fills h) i w z)
      (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,LimeProfile.singles] at r;omega

theorem twenty (h : Mixed A M) (bad : A.length+M.length < 2^d) : 20 ≤ A.length := by
  apply Nat.le_of_not_gt;intro s
  exact Nat.not_lt_of_ge (throughNineteen d A M h (by omega)) bad

end Ternary.Ray
