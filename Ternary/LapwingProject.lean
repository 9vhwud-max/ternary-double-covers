import Ternary.LapwingFull

/-! Deleting an arbitrary coordinate, with every side condition retained. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem first_cut {α : Type} (z : Word α (d+1)) : shrink z 0 = z.2 := by
  cases d <;> rfl

theorem first_bucket (T : Data n (d+1)) (b : G n) (v : Fin 3) (f : Box d → Nat) :
    total (KiteCore.bucket (book T b) 0 (Side.omitOne v)) f =
    total (book T.2 (op b (col T.1 v))) f := by
  rw [KiteCore.bucketSum,cut_sum]
  have g (u : Fin 3) :
      (fun z : Box d => if axis (n := d+1) (Side.omitOne u,z) 0 = Side.omitOne v
        then f (shrink (n := d) (Side.omitOne u,z) 0) else 0) =
      (fun z => if u = v then f z else 0) := by
    funext z
    rw [first_cut (d := d) (Side.omitOne u,z)]
    change (if Side.omitOne u = Side.omitOne v then f z else 0) = _
    simp
  rw [g,g,g]
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [col,total_const,nil_right]

theorem next_bucket (T : Data n (d+2)) (b : G n) (i : Fin (d+1)) (v : Fin 3)
    (f : Box (d+1) → Nat) :
    total (KiteCore.bucket (book T b) i.succ (Side.omitOne v)) f =
      total (KiteCore.bucket (book T.2 (op b T.1.1)) i (Side.omitOne v))
        (fun z => f (Side.omitOne 0,z)) +
      total (KiteCore.bucket (book T.2 (op b T.1.2)) i (Side.omitOne v))
        (fun z => f (Side.omitOne 1,z)) +
      total (KiteCore.bucket (book T.2 b) i (Side.omitOne v))
        (fun z => f (Side.omitOne 2,z)) := by
  rw [KiteCore.bucketSum,cut_sum,KiteCore.bucketSum,KiteCore.bucketSum,KiteCore.bucketSum]
  rfl

theorem project (T : Data n (d+1)) (b : G n) (i : Fin (d+1)) (v : Fin 3)
    (f : Box d → Nat) :
    total (KiteCore.bucket (book T b) i (Side.omitOne v)) f =
      total (book (shrink T i) (op b (col (axis T i) v))) f := by
  induction d generalizing b with
  | zero => rw [show i = 0 by omega]; exact first_bucket T b v f
  | succ d ih =>
    cases i using Fin.cases with
    | zero => exact first_bucket T b v f
    | succ j =>
      erw [next_bucket,ih,ih,ih,cut_sum]
      rw [right_comm b T.1.1,right_comm b T.1.2]
      rfl

theorem triangle (T : Data n (n+1)) (b : G n) (i : Fin (n+1)) (x : Point n)
    (t : Thin (counts (shrink T i) x)) (v : Fin 3) :
    carriers (book T b) i x v = 1 := by
  have e := project T b i v (fun z => hit z x)
  exact e.trans (full _ _ t _)

end Ternary.Lapwing
