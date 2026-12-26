import Ternary.KittiwakeSource

/-! An old source can be read back from its four line counts. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


theorem commute (x : Window d) (i : Fin (d+1)) (j : Fin d) (a v : Cut) :
    extendAt (put x j v) i a = put (extendAt x i a) (old i j) v := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Prod.ext rfl (ih x.2 r k)

def Pull (L U : List (Box (d+1))) (i : Fin (d+1)) (A M : List (Box d)) :=
  ∀ j x, Source A M j x → ∃ y, Source L U (old i j) y ∧ ∀ k, axis y (old i k)=axis x k

theorem shown {i : Fin (d+1)} (r : Pull L U i A M) (j k : Fin d) (u : Cut) :
    display A M j k u → display L U (old i j) (old i k) u := by
  rintro ⟨x,g,b⟩
  obtain ⟨y,h,e⟩ := r _ _ g
  exact ⟨y,h,(e k).trans b⟩

theorem pull_of_counts {i : Fin (d+1)} {t : Cut}
    (h : ∀ x, Active.count L (extendAt x i t) = Active.count A x)
    (z : ∀ x, Active.count U (extendAt x i t) ≤ Active.count M x) : Pull L U i A M := by
  rintro j x ⟨e,a,b,c⟩
  refine ⟨extendAt x i t,⟨(old_window x i t j).trans e,(h x).trans a,
    Nat.eq_zero_of_le_zero (Nat.le_trans (z x) (Nat.le_of_eq b)),?_⟩,old_window x i t⟩
  simp only [allAt,sum4,sum3,←commute,h] at c ⊢
  exact c

theorem pull_letter (L U : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    Pull L U i (restrictList L i v) (restrictList U i v) :=
  pull_of_counts (NovaCover.fixedCount L i v) (fun x => Nat.le_of_eq (NovaCover.fixedCount U i v x))

theorem pull_free (L U : List (Box (d+1))) (i : Fin (d+1)) :
    Pull L U i (singles L i) (singles U i) :=
  pull_of_counts (t:=none) (NovaCover.freeCount L i) (fun x => Nat.le_of_eq (NovaCover.freeCount U i x))

theorem pull_extra (L U : List (Box (d+1))) (i : Fin (d+1)) (W : List (Box d)) :
    Pull L U i (singles L i) (singles U i ++ W) := by
  apply pull_of_counts (t:=none) (NovaCover.freeCount L i)
  intro x
  rw [← show KiteFace.star i x=extendAt x i none from rfl,NovaCover.freeCount]
  simp [Active.count,total]

end Ternary.Kittiwake
