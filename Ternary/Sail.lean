import Ternary.SailNetwork

/-! No size or dimension bound: it suffices that surplus singleton
coordinates are never shared by a single ordinary occurrence. -/
namespace Ternary.Sail
open Lower Chart DawnMix HaloAxis HaloLiftAxis Active CometInd SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {r : Nat}

open Peak

theorem solo {A M : List (Box (d+1))} (h : Mixed A M)
    (i : Fin (d+1)) (missing : ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v)
    (pp : Ray.Pairs (singles A i)) :
    2^d ≤ total A (flag i)+total M (flag i)+1 := by
  obtain ⟨v,t⟩ := missing
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have u := LimeFree.evenSingles p i
  have w := singlesFill p (fills h) i v t
  rw [←LimeProfile.singles,←LimeProfile.singles]
  by_cases nz : 0<(singles A i).length
  · by_cases bad : (singles A i).length+(singles M i).length ≤ 2^d
    · have := terminal u pp w nz (free (one h) i) bad;omega
    omega
  have := Ray.relaxed u w 0
  rw [show (singles A i).length=0 by omega,show rate 0 0=0 by rfl] at this;omega

theorem network (h : Mixed A M) (sp : Sparse A) (p : Scattered A) :
    2^d ≤ A.length+M.length := by
  induction d with
  | zero =>
    have k : total A (fun _ => 1)+2*total M (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k;omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    have lo (i j) : 2^d ≤ lengths A i j + lengths M i j := by
      refine ih (sliceMixed h i j) (lowered sp i ?_) (down p i j)
      intro b m
      obtain ⟨c,g,rfl⟩ := List.mem_map.mp m
      exact ⟨c,(List.mem_filter.mp g).1,rfl⟩
    have room (i : Fin (d+1)) : total A (flag i)+total M (flag i)+2 ≤ 2^d := by
      have a := axisLengths A i
      have b := axisLengths M i
      have := lo i 0;have := lo i 1;have := lo i 2
      unfold sum3 at a b
      rw [Nat.pow_succ] at bad;omega
    have heavy (i) : total A (tag i)=0 ∨ 17 ≤ total A (tag i) := by
      change total A (flag i)=0 ∨ 17 ≤ total A (flag i)
      by_cases q : 1 ≤ total A (flag i) ∧ total A (flag i) ≤ 16
      · have := sparseAxis h sp i q.1 (by omega)
        have := room i;omega
      omega
    have all (i) : ∀ b ∈ A, ∃ v, axis b i=.omitOne v := by
      rcases sp i with e|y
      · exact e
      have := solo h i y (isolated p heavy i);have := room i;omega
    have nz := Ray.twenty h bad
    have := Wall.barrier A M (by intro z;rw [z] at nz;contradiction)
      (fun b m => NovaChangeTwo.allPair b (fun i => all i b m)) h
    omega

theorem twentyOne (h : Mixed A M) (bad : A.length+M.length < 2^d) : 21 ≤ A.length := by
  apply Nat.le_of_not_gt;intro s
  exact Nat.not_lt_of_ge (throughTwenty d A M h (by omega)) bad

end Ternary.Sail
