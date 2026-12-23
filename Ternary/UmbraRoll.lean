import Ternary.UmbraAllowance

/-! Retain three disjoint colours only on fixed faces. On a free
face, buy back a missing type by adding the actual projected boxes. -/
namespace Ternary.Umbra
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
set_option maxHeartbeats 3900000
variable {d : Nat} {A M : List (Box d)}

open Peak

theorem glue {A M : List (Box (d+1))} (p : FlareCut.Balanced A) (h : Fills A M)
    (i : Fin (d+1)) (v : Fin 3) :
    Fills (singles A i) (singles M i ++ KiteCore.bucket A i (.omitOne v)) := by
  intro x
  have u := NovaCover.point p i v x
  have t := h (KiteFace.star i x)
  rw [NovaCover.freeCount] at t
  have l (L U : List (Box d)) : count (L++U) x=count L x+count U x := by
    simp [count,total]
  rw [l];omega

theorem freeBands {A M : List (Box (d+1))} (p : FlareCut.Balanced A)
    (h : Fills A M) (i : Fin (d+1)) (v : Fin 3) :
    Bands (2^d) (total A (flag i)) (total M (flag i)+(hue A i v).length) := by
  have t := bands (LimeFree.evenSingles p i) (glue p h i v)
  rw [LimeProfile.singles,List.length_append,LimeProfile.singles,LimeFree.hueSize] at t
  exact t

theorem crowded {f b u T : Nat} (w : Bands T f (u+b)) (n : 3*b+f ≤ 21) (z : 12 ≤ f) :
    T ≤ u+f+3 := by
  unfold Bands at w
  omega

private theorem three {x y : Fin 3 → Nat} {T : Nat} (n : sum3 x ≤ 30)
    (h : ∀ j, Bands T (x j) (y j)) (a : ∀ j, T ≤ x j+y j+2) :
    3*T ≤ sum3 x+sum3 y+2 := by
  have piece (j) : (x j≤14 ∧ T≤x j+y j) ∨ (15≤x j ∧ T≤x j+y j+1) ∨
      (17≤x j ∧ T≤x j+y j+2) := by
    have u := h j;have := a j;unfold Bands at u;omega
  unfold sum3 at *
  rcases piece 0 with u|u|u <;> rcases piece 1 with v|v|v <;>
    rcases piece 2 with w|w|w <;> omega

theorem roll (p : FlareCut.Balanced A) (h : Fills A M) (c : Sail.Palette M 3)
    (n : A.length ≤ 21) : 2^d ≤ A.length+M.length+2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases low : ∀ i, total A (flag i) ≤ 11
    · exact Tide.paletteEleven p h c (by omega) (by intro i;rw [Tide.countUnit];exact low i)
    obtain ⟨i,z⟩ : ∃ i, 12 ≤ total A (flag i) := by
      apply Classical.byContradiction;intro no
      exact low fun i => Nat.le_of_not_gt (fun y => no ⟨i,y⟩)
    obtain ⟨v,l,_⟩ := Quartz.minimum A i
    have f := crowded (freeBands p h i v) (Nat.le_trans l n) z
    have a := axisLengths A i
    have m := axisLengths M i
    have fix (j) : Fills (restrictList A i j) (restrictList M i j) := by
      intro x;rw [←NovaCover.fixedMark,←NovaCover.fixedCount];exact h _
    have q := three (x:=lengths A i) (y:=lengths M i) (T:=2^d) (by omega)
      (fun j => bands (LimeProfile.fixed p i j) (fix j))
      (fun j => ih (LimeProfile.fixed p i j) (fix j) (Sail.face c i j)
        (Nat.le_trans (capFace _ _ _) n))
    rw [Nat.pow_succ];omega

end Ternary.Umbra
