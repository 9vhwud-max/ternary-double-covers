import Ternary.ValeSmall

/-! At four units of deficit the support cut skips the entire
intermediate range. This controls the price after two empty
minimum faces have each supplied an extra colour. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


private theorem three {x y : Fin 3 → Nat} {T : Nat} (t : sum3 x ≤ 31)
    (p : ∀ j, Steps T (x j) (y j)) (h : ∀ j, T ≤ x j+y j+3) :
    3*T ≤ sum3 x+sum3 y+3 := by
  have l (j) : (x j≤14 ∧ T≤x j+y j) ∨ (15≤x j ∧ T≤x j+y j+1) ∨
      (17≤x j ∧ T≤x j+y j+3) := by
    have := (p j).2.1;have := (p j).2.2.1;have := h j;omega
  unfold sum3 at *
  rcases l 0 with u|u|u <;> rcases l 1 with v|v|v <;>
    rcases l 2 with w|w|w <;> omega

theorem five (p : FlareCut.Balanced A) (h : Fills A M) (r : Sail.Palette M 5)
    (n : A.length ≤ 23) : 2^d ≤ A.length+M.length+3 := by
  induction d with
  | zero => omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    by_cases q : ∀ i, total A (flag i) ≤ 8
    · by_cases nz : 0 < A.length
      · have := quiet p h r nz (fun i => by rw [Tide.countUnit];exact q i);omega
      have := (bands p h).1 (by omega);omega
    obtain ⟨i,z⟩ : ∃ i, 9 ≤ total A (flag i) := by
      apply Classical.byContradiction;intro no
      exact q fun i => Nat.le_of_not_gt (fun k => no ⟨i,k⟩)
    have big : 15 ≤ total A (flag i) := jump p h n i z (by omega)
    obtain ⟨v,l,_⟩ := Quartz.minimum A i
    have f := projected p h i v
    have u : 2^d ≤ total A (flag i)+total M (flag i)+4 := by
      unfold Steps at f;omega
    have a := axisLengths A i
    have m := axisLengths M i
    have w := three (x:=lengths A i) (y:=lengths M i) (T:=2^d) (by omega)
      (fun j => steps (LimeProfile.fixed p i j) (fixed h i j))
      (fun j => ih (LimeProfile.fixed p i j) (fixed h i j) (Sail.face r i j)
        (Nat.le_trans (capFace _ _ _) n))
    rw [Nat.pow_succ] at bad;omega

end Ternary.Vale
