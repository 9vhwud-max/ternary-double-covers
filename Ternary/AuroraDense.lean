import Ternary.SurgePayGrid
import Ternary.SurgeTightPeak
import Ternary.ActiveFiveReduction

/-! Arbitrary ordinary slices inherit all field arrows. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}


def skip : {d : Nat} → Fin (d+1) → Fin d → Fin (d+1)
  | 0, _, j => Fin.elim0 j
  | d+1, i, j => Fin.cases (motive:=fun _ => Fin (d+2)) j.succ
      (fun r => Fin.cases (motive:=fun _ => Fin (d+2)) 0
        (fun k => (skip r k).succ) j) i

theorem split (f : Fin (n+1) → Nat) (i : Fin (n+1)) :
    sumI f = f i + sumI (fun j => f (skip i j)) := by
  induction n with
  | zero => rw [show i=0 by omega];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      rw [sumI,ih _ r]
      change f 0 + (f r.succ + sumI (fun j => f (skip r j).succ)) =
        f r.succ + (f 0 + sumI (fun j => f (skip r j).succ))
      omega

theorem side {α : Type} (x : Word α (n+1)) (i : Fin (n+1)) (j : Fin n) :
    axis (shrink x i) j = axis x (skip i j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact ih x.2 r k

theorem extend_put (x : Window n) (i : Fin (n+1)) (j : Fin n) (a v : Cut) :
    extendAt (put x j v) i a = put (extendAt x i a) (skip i j) v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Prod.ext rfl (ih x.2 r k)

theorem mark_slice (x : Window n) (b : Box (n+1)) (i : Fin (n+1)) (j : Fin n) (a : Fin 3) :
    markAt (extendAt x i (some a)) b (skip i j) =
      (axis b i).hit a * markAt x (shrink b i) j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      cases j using Fin.cases with
      | zero =>
        change isPair b.1 * vol (extendAt x.2 r (some a)) b.2 =
          (axis b.2 r).hit a * (isPair b.1 * vol x.2 (shrink b.2 r))
        rw [oddSlice_vol,Nat.mul_left_comm];rfl
      | succ k =>
        change overlap x.1 b.1 * markAt (extendAt x.2 r (some a)) b.2 (skip r k) =
          (axis b.2 r).hit a * (overlap x.1 b.1 * markAt x.2 (shrink b.2 r) k)
        rw [ih,Nat.mul_left_comm]

theorem field_slice (L : List (Box (n+1))) (i : Fin (n+1)) (j : Fin n) (a : Fin 3)
    (x : Window n) :
    field (restrictList L i a) j x = field L (skip i j) (extendAt x i (some a)) := by
  unfold field;rw [restrict_total]
  simp only [mark_slice]

variable {L : List (Box (n+1))} {i : Fin (n+1)} {j k : Fin n} {a : Fin 3}

theorem arrow (e : changes (restrictList L i a) j k) :
    changes L (skip i j) (skip i k) := by
  obtain ⟨x,v,r,s⟩ := e
  rw [field_slice] at r
  rw [field_slice,field_slice,extend_put] at s
  exact ⟨_,_,r,s⟩

theorem path (e : Path (restrictList L i a) j k) : Path L (skip i j) (skip i k) := by
  induction e with
  | nil => exact .nil _
  | step _ g ih => exact .step ih (arrow g)

theorem smaller (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (j k : Fin n) :
    component (restrictList L i a) j k ≤ component L (skip i j) (skip i k) := by
  unfold component
  split
  · rename_i t
    rw [ite_eq_left (And.intro (path t.1) (path t.2))];exact Nat.le_refl _
  exact Nat.zero_le _

theorem inherit_size (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (j : Fin n) :
    sumI (component (restrictList L i a) j) + component L (skip i j) i ≤
      sumI (component L (skip i j)) := by
  have t := sumI_mono (smaller L i a j)
  rw [split _ i];omega

theorem inherit_five (w : Five L) (i : Fin (n+1)) (a : Fin 3) : Five (restrictList L i a) := by
  intro j;have := inherit_size L i a j;have := w (skip i j);omega

end Ternary.AuroraDense
