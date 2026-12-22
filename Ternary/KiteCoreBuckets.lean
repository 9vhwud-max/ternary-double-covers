import Ternary.KiteCoreRank
import Ternary.HaloAxis
import Ternary.IrisEnergy

/-! All six side classes are themselves even lists after deletion
of a coordinate on which no actual edge changes sides. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix CometCore HaloAxis
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

def bucket (A : List (Box (d+1))) (i : Fin (d+1)) (s : Side) :=
  (A.filter fun b => decide (axis b i=s)).map (fun b => shrink b i)

theorem bucketSum (A : List (Box (d+1))) (i : Fin (d+1)) (s : Side) (f : Box d → Nat) :
    total (bucket A i s) f =
    total A (fun b => if axis b i=s then f (shrink b i) else 0) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold bucket at ih ⊢
    by_cases e : axis b i=s <;> simp [e,ih]

private theorem ext (b : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit b (extendAt p i v) = (axis b i).hit v * hit (shrink b i) p := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change b.1.hit p.1 * hit b.2 (extendAt p.2 j v) =
        (axis b.2 j).hit v * (b.1.hit p.1 * hit (shrink b.2 j) p.2)
      rw [ih,Nat.mul_left_comm]

theorem classTwice (h : Twice A) (quiet : ¬Changes A i) (s : Side) :
    Twice (bucket A i s) := by
  intro p
  let f (b : Box (d+1)) := if axis b i=s then hit (shrink b i) p else 0
  have y : tally (bucket A i s) p = total A f := bucketSum A i s (fun b => hit b p)
  rw [y]
  by_cases u : ∃ b ∈ A, axis b i=s ∧ hit (shrink b i) p=1
  · obtain ⟨b,m,e,k⟩ := u
    have a (z : Side) : ∃ v, z.hit v = 1 := by
      cases z with
      | one j | omitOne j => revert j;decide
    obtain ⟨v,hv⟩ := a s
    have z (c) (n : c ∈ A) : f c = hit c (extendAt p i v) := by
      by_cases w : axis c i=s
      · simp [f,w,ext,hv]
      have g : hit c (extendAt p i v) = 0 := by
        rcases hitBit c (extendAt p i v) with y|y
        · exact y
        exact False.elim (quiet ⟨_,c,n,b,m,y,by rw [ext,e,k,hv],by rw [e];exact w⟩)
      simp [f,w,g]
    have eq : total A f = tally A (extendAt p i v) :=
      Nat.le_antisymm
        (total_le A f (fun c => hit c (extendAt p i v)) (fun c n => Nat.le_of_eq (z c n)))
        (total_le A (fun c => hit c (extendAt p i v)) f (fun c n => Nat.le_of_eq (z c n).symm))
    rw [eq];exact h _
  left
  have z (b) (m : b ∈ A) : f b ≤ 0 := by
    unfold f
    split
    · next e => rcases hitBit (shrink b i) p with k|k;omega;exact False.elim (u ⟨b,m,e,k⟩)
    · exact Nat.le_refl _
  have := total_le A f (fun _ => 0) z
  simpa [total_const] using this

private theorem fullVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) :
    vol (extendAt x i none) b = size (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j none) b.2 =
        size (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem classVol (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    total A (vol (extendAt x i none)) =
    sum3 (fun v => total (bucket A i (.one v)) (vol x)) +
    2*sum3 (fun v => total (bucket A i (.omitOne v)) (vol x)) := by
  simp only [sum3,bucketSum,←total_plus,←total_scale]
  apply congrArg (total A)
  funext b
  rw [fullVol]
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [size,tri,Side.hit]

theorem classLength (A : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => (bucket A i (.one v)).length) = total A (flag i) := by
  have e (v) : (bucket A i (.one v)).length =
      total A (fun b => if axis b i=.one v then 1 else 0) := by
    simpa only [total_const,Nat.one_mul] using bucketSum A i (.one v) (fun _ => 1)
  simp only [sum3,e,←total_plus]
  apply congrArg (total A);funext b
  unfold flag
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [size,tri,Side.hit]

theorem star (h : Twice A) (quiet : ¬Changes A i) (x : Window d) :
    bit A (extendAt x i none) ≤ sum3 (fun v => bit (bucket A i (.one v)) x) := by
  have u (s) := even (classTwice h quiet s) x
  have := u (.one 0);have := u (.one 1);have := u (.one 2)
  have := u (.omitOne 0);have := u (.omitOne 1);have := u (.omitOne 2)
  unfold bit
  rw [classVol]
  simp only [sum3]
  omega

end Ternary.KiteCore
