import Ternary.ValeBalance

/-! The three-colour estimate survives through twenty-three.
At the unique extremal profile, use the five-colour estimate
on the free child, not the unlimited-palette band. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


theorem roll23 (p : FlareCut.Balanced A) (h : Fills A M) (r : Sail.Palette M 3)
    (n : A.length ≤ 23) : 2^d ≤ A.length+M.length+2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases q : ∀ i, total A (flag i) ≤ 11
    · exact Tide.paletteEleven p h r n (fun i => by rw [Tide.countUnit];exact q i)
    obtain ⟨i,z⟩ : ∃ i, 12 ≤ total A (flag i) := by
      apply Classical.byContradiction;intro no
      exact q fun i => Nat.le_of_not_gt (fun k => no ⟨i,k⟩)
    obtain ⟨v,l,e⟩ := Quartz.minimum A i
    let c := fun j => lengths A i j+lengths M i j
    have a := axisLengths A i
    have m := axisLengths M i
    have cost : total M (flag i)+sum3 c=2*M.length+sum3 (lengths A i) := by
      simp only [c,sum3] at m ⊢;omega
    have row (j) : Row (2^d) (lengths A i j) (c j) := by
      have b := LimeProfile.fixed p i j
      have u := fixed h i j
      have t := steps b u
      exact ⟨t.1,t.2.1,t.2.2.1,ih b u (Sail.face r i j) (Nat.le_trans (capFace _ _ _) n)⟩
    apply Nat.le_of_not_gt;intro bad
    rw [Nat.pow_succ] at bad
    obtain ⟨w,u,j,k⟩ := forced n z a cost l (fun j => (e j).1)
      row (projected p h i v) (by omega)
    have col := fiveLayers h r i j (by
      intro y ne;have t := k y ne;unfold c at t;omega)
    have miss (b) (t : b ∈ A) (eq : axis b i=.omitOne v) : False := by
      have o : b ∈ hue A i v := List.mem_filter.mpr ⟨t,by simp [eq]⟩
      rw [List.length_eq_zero_iff.mp w] at o;contradiction
    have g := five (LimeFree.evenSingles p i) (singlesFill p h i v miss) col
      (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,LimeProfile.singles] at g;omega

end Ternary.Vale
