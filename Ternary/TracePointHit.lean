import Ternary.TracePointWords

/-! Agreement of a pair indicator with the original box model. -/
namespace Ternary.TracePoint
open Cycle Lift
set_option maxHeartbeats 10500000
set_option maxRecDepth 10506

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceCount (sealedList correction)
open TraceSpace (Rank)
variable {R P : List (Box n)} {A : List (Pt n)}
theorem iffHit : Hit x y ↔ hit (pair x) (point y)=1 := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    change Hit x y ↔ (Side.omitOne (x 0)).hit (y 0) *
      hit (pair fun i : Fin n => x i.succ) (point fun i : Fin n => y i.succ)=1
    rw [Side.hit]
    split
    next e =>
      constructor
      · intro p; exact False.elim (p 0 e)
      intro p; simp at p
    next e =>
      rw [Nat.one_mul,←ih]
      constructor
      · exact fun h i => h i.succ
      intro h i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact h i

theorem binary (b : Box n) (y : Point n) : hit b y=0 ∨ hit b y=1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have v : b.1.hit y.1=0 ∨ b.1.hit y.1=1 := by
      cases b.1 <;> simp only [Side.hit] <;> split <;> simp
    rw [hit]
    rcases v with z|z
    · rw [z,Nat.zero_mul]; exact Or.inl rfl
    rw [z,Nat.one_mul]; exact ih _ _

theorem miss (t : ¬Hit x y) : hit (pair x) (point y)=0 :=
  (binary _ _).resolve_right (fun h => t (iffHit.mpr h))

end Ternary.TracePoint
