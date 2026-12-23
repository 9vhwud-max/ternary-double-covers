import Ternary.SailPalette

/-! Rounding at the last singleton projection preserves the stronger
price even without pointwise ordinary multiplicity constraints. -/
namespace Ternary.Sail
open Lower Chart DawnMix HaloAxis HaloLiftAxis Active CometInd SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {r : Nat}

theorem rule : Rule 21 19 3 := by
  intro s g p u k
  by_cases small : s ≤ 18
  · have t := eighteenRule s g p small k;omega
  have t := k 3
  change 96*(s+g)+48 ≤ (95+s)*s at t
  rcases (show s=19 ∨ s=20 ∨ s=21 by omega) with rfl|rfl|rfl <;> omega

theorem allowance (p : FlareCut.Balanced A) (q : Sparse A) (h : Fills A M)
    (s : A.length ≤ 21) : 2^d ≤ M.length+A.length+3 := by
  have := Quartz.lift rule p q h s;omega

theorem terminal (p : FlareCut.Balanced A) (e : Ray.Pairs A) (h : Fills A M)
    (nz : 0 < A.length) (w : Palette M r) (bad : A.length+M.length ≤ 2^d) :
    2^d+2 ≤ A.length+M.length+r := by
  have z := increment p (fun b m => (Quartz.complete b).mpr (fun i => e i b m)) nz h bad
  have := cap w;omega

theorem lift (p : FlareCut.Balanced A) (q : Sparse A) (h : Fills A M)
    (s : A.length ≤ 21) (w : Palette M 3) : 17*2^d ≤ 17*M.length+19*A.length := by
  induction d with
  | zero =>
    by_cases a : 0 < A.length
    · omega
    exact Quartz.lift eighteenRule p q h (by omega)
  | succ d ih =>
    by_cases z : A.length ≤ 18
    · exact Quartz.lift eighteenRule p q h z
    by_cases e : Ray.Pairs A
    · by_cases bad : A.length+M.length ≤ 2^(d+1)
      · have := terminal p e h (by omega) w bad;omega
      omega
    obtain ⟨i,v,t⟩ : ∃ i v, ∀ c ∈ A, axis c i ≠ .omitOne v := by
      apply Classical.byContradiction;intro no
      exact e fun i => (q i).resolve_right (fun ⟨v,g⟩ => no ⟨i,v,g⟩)
    have fixed (j) : 17*2^d ≤ 17*Peak.lengths M i j+19*Peak.lengths A i j := by
      refine ih (LimeProfile.fixed p i j) (lowered q i ?_) ?_
        (Nat.le_trans (Peak.capFace _ _ _) s) (face w i j)
      · intro b m
        obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
        exact ⟨c,(List.mem_filter.mp k).1,rfl⟩
      intro x
      rw [←NovaCover.fixedMark,←NovaCover.fixedCount]
      exact h _
    have f := singlesFill p h i v t
    have a := Peak.axisLengths A i
    have b := Peak.axisLengths M i
    have := fixed 0;have := fixed 1;have := fixed 2
    unfold sum3 at a b
    rw [Nat.pow_succ]
    by_cases y : total A (flag i) ≤ 18
    · have l := Quartz.lift eighteenRule (LimeFree.evenSingles p i) (singlesSparse q i)
        f (by rw [LimeProfile.singles];exact y)
      rw [LimeProfile.singles,LimeProfile.singles] at l;omega
    have k := allowance (LimeFree.evenSingles p i) (singlesSparse q i)
      f (by rw [LimeProfile.singles];exact Nat.le_trans (Peak.capAxis _ _) s)
    rw [LimeProfile.singles,LimeProfile.singles] at k
    have bnd : 3*2^d ≤ Peak.lengths M i 0+Peak.lengths M i 1+Peak.lengths M i 2+
        (Peak.lengths A i 0+Peak.lengths A i 1+Peak.lengths A i 2)+2 := by omega
    omega

end Ternary.Sail
