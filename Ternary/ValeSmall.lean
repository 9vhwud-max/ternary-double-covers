import Ternary.ValePalette

/-! The low-frequency test gains one more integer whenever the
ordinary list is nonempty. Keep this gain on very short faces. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


theorem quiet {r : Nat} (p : FlareCut.Balanced A) (h : Fills A M)
    (c : Sail.Palette M r) (nz : 0 < A.length)
    (a : ∀ i, total A (fun b => Tide.unit (axis b i)) ≤ 8) :
    2^d+2 ≤ A.length+M.length+r ∨ 2^d < A.length+M.length := by
  by_cases le : A.length+M.length ≤ 2^d
  · left
    have u := Tide.byAxis p h a
    have z := Sail.cap c
    apply Nat.le_of_not_gt;intro bad
    have pure (b) (m : b ∈ A) : bonus b=1 := by
      have e := CometInd.member Tide.other m
      have l : Tide.other b=0 := by omega
      unfold Tide.other bonus at *
      split at l <;> simp_all
    have := Sail.terminal p (fun i b m => (complete b).mp (pure b m) i)
      h nz c le
    omega
  right;omega

def Steps (T s m : Nat) :=
    (0 < s → s ≤ 9 → T+1 ≤ s+m) ∧ (s ≤ 14 → T ≤ s+m) ∧
    (s ≤ 16 → T ≤ s+m+1) ∧ (s ≤ 18 → T ≤ s+m+2) ∧
    (s ≤ 21 → T ≤ s+m+3) ∧ (s ≤ 23 → T ≤ s+m+4)

theorem steps (p : FlareCut.Balanced A) (h : Fills A M) :
    Steps (2^d) A.length M.length :=
  ⟨fun u k => strictNine p h k u,(bands p h).1,(bands p h).2.1,(bands p h).2.2.1,
    (bands p h).2.2.2,four p h⟩

theorem projected {A M : List (Box (d+1))} (p : FlareCut.Balanced A)
    (h : Fills A M) (i : Fin (d+1)) (v : Fin 3) :
    Steps (2^d) (total A (flag i)) (total M (flag i)+(hue A i v).length) := by
  have t := steps (LimeFree.evenSingles p i) (glue p h i v)
  rw [LimeProfile.singles,List.length_append,LimeProfile.singles,LimeFree.hueSize] at t
  exact t

private theorem one {x y : Fin 3 → Nat} {T : Nat} (t : sum3 x ≤ 27)
    (p : ∀ j, Steps T (x j) (y j)) (h : ∀ j, T ≤ x j+y j+1) :
    3*T ≤ sum3 x+sum3 y+1 := by
  have l (j) := (p j).2.1
  have := h 0;have := h 1;have := h 2
  have := l 0;have := l 1;have := l 2
  unfold sum3 at *;omega

theorem small (p : FlareCut.Balanced A) (h : Fills A M) (r : Sail.Palette M 3)
    (n : A.length ≤ 18) : 2^d ≤ A.length+M.length+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases q : ∀ i, total A (flag i) ≤ 8
    · by_cases nz : 0 < A.length
      · have := quiet p h r nz (fun i => by rw [Tide.countUnit];exact q i);omega
      have := (bands p h).1 (by omega);omega
    obtain ⟨i,z⟩ : ∃ i, 9 ≤ total A (flag i) := by
      apply Classical.byContradiction;intro no
      exact q fun i => Nat.le_of_not_gt (fun k => no ⟨i,k⟩)
    obtain ⟨v,l,_⟩ := Quartz.minimum A i
    have f := projected p h i v
    have u : 2^d ≤ total A (flag i)+total M (flag i)+2 := by
      unfold Steps at f;omega
    have a := axisLengths A i
    have m := axisLengths M i
    have w := one (x:=lengths A i) (y:=lengths M i) (T:=2^d) (by omega)
      (fun j => steps (LimeProfile.fixed p i j) (fixed h i j))
      (fun j => ih (LimeProfile.fixed p i j) (fixed h i j) (Sail.face r i j)
        (Nat.le_trans (capFace _ _ _) n))
    rw [Nat.pow_succ];omega

end Ternary.Vale
