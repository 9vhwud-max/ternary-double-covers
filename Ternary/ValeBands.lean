import Ternary.UmbraFloor

/-! The short negative band and the fourth upper band. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


theorem fixed {A M : List (Box (d+1))} (h : Fills A M) (i : Fin (d+1)) (j : Fin 3) :
    Fills (restrictList A i j) (restrictList M i j) := by
  intro x;rw [←NovaCover.fixedMark,←NovaCover.fixedCount];exact h _

theorem strictPure (p : FlareCut.Balanced A) (h : Fills A M)
    (n : A.length ≤ 9) (nz : 0 < A.length)
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    2^d+1 ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  have q := pureBound p (fun b m => (complete b).mpr (fun i => a i b m)) nz h (by omega) 2
  change 48*2^d+24 ≤ rate 2 A.length+48*M.length at q
  have t : rate 2 A.length ≤ 48*A.length :=
    (by decide +kernel : ∀ j : Fin 10, rate 2 j.val ≤ 48*j.val) ⟨_,by omega⟩
  omega

theorem strictNine (p : FlareCut.Balanced A) (h : Fills A M)
    (n : A.length ≤ 9) (nz : 0 < A.length) : 2^d+1 ≤ A.length+M.length := by
  induction d with
  | zero =>
    have := Mint.noUnit p;omega
  | succ d ih =>
    by_cases pair : ∀ i, total A (flag i)=0
    · exact strictPure p h n nz (fun i => Mint.pairs (pair i))
    obtain ⟨i,hi⟩ : ∃ i, 0 < total A (flag i) := by
      apply Classical.byContradiction;intro no
      exact pair fun i => Nat.eq_zero_of_not_pos (fun y => no ⟨i,y⟩)
    have a := axisLengths A i
    have b := axisLengths M i
    have u := capAxis A i
    by_cases s : total A (flag i)<A.length
    · have r := price p h i 2
      change 48*2^(d+1)+total A (flag i)*(A.length-total A (flag i)) ≤
        rate 2 A.length+48*M.length at r
      have t : rate 2 A.length ≤ 48*A.length :=
        (by decide +kernel : ∀ j : Fin 10, rate 2 j.val ≤ 48*j.val) ⟨_,by omega⟩
      have := Nat.mul_pos hi (Nat.sub_pos_of_lt s)
      omega
    obtain ⟨v,e⟩ := missingSide A i (by omega)
    have g := ih (LimeFree.evenSingles p i) (singlesFill p h i v e)
      (by rw [LimeProfile.singles];omega) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,LimeProfile.singles] at g
    have l (j) : 2^d ≤ lengths A i j + lengths M i j ∧
        (0 < lengths A i j → 2^d+1 ≤ lengths A i j+lengths M i j) := by
      have z := fixed h i j
      have w := LimeProfile.fixed p i j
      have r := Nat.le_trans (capFace A i j) n
      exact ⟨(bands w z).1 (Nat.le_trans r (by decide)),ih w z r⟩
    have := l 0;have := l 1;have := l 2
    unfold sum3 at a b
    rw [Nat.pow_succ];omega

theorem rule : Rule 23 11 2 := by
  intro s g lo hi v
  by_cases t : s ≤ 21
  · have := Sail.rule s g lo t v;omega
  have z := v 3
  change 96*(s+g)+48 ≤ (95+s)*s at z
  rcases (show s=22 ∨ s=23 by omega) with rfl|rfl <;> omega

theorem four (p : FlareCut.Balanced A) (h : Fills A M) (n : A.length ≤ 23) :
    2^d ≤ A.length+M.length+4 := by
  by_cases sp : Sparse A
  · have := Quartz.lift rule p sp h n;omega
  have e := rebate p h sp 3
  change 96*2^d+_ ≤ rate 3 A.length + 96*M.length + 4 at e
  have t : rate 3 A.length+4 < 96*(A.length+5)+2*A.length :=
    (by decide +kernel : ∀ j : Fin 24, rate 3 j.val+4 < 96*(j.val+5)+2*j.val)
      ⟨_,by omega⟩
  omega

theorem jump (p : FlareCut.Balanced A) (h : Fills A M) (n : A.length ≤ 23)
    (i : Fin d) (z : 9 ≤ total A (Sail.tag i)) (k : A.length+M.length+4 ≤ 2^d) :
    15 ≤ total A (Sail.tag i) := by
  have u := price p h i 3
  let f := total A (Sail.tag i)
  change 96*2^d+f*(A.length-f) ≤ rate 3 A.length+96*M.length at u
  change 9 ≤ f at z
  change 15 ≤ f
  by_cases e : 15 ≤ f
  · exact e
  have t : rate 3 A.length < 96*(A.length+4)+f*(A.length-f) ∨ 15 ≤ f :=
    (by decide +kernel : ∀ s : Fin 24, ∀ j : Fin 15, 9 ≤ j.val →
      rate 3 s.val < 96*(s.val+4)+j.val*(s.val-j.val) ∨ 15 ≤ j.val)
      ⟨A.length,Nat.lt_succ_of_le n⟩ ⟨f,Nat.lt_of_not_ge e⟩ z
  omega

end Ternary.Vale
