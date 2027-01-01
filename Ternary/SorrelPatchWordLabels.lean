import Ternary.SorrelPatchWordPast

/-! Counting past owners and extracting an occurrence. -/
namespace Ternary.SorrelPatchWord
open Cycle Lift
set_option maxHeartbeats 15220000
set_option maxRecDepth 15226

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
theorem count (h : Double A) (P : List (Point n)) :
    (past A P).length=2*P.length := by
  induction P with
  | nil => rfl
  | cons z P ih =>
    rw [cons,List.length_append,ih,SorrelSmallBody.two h,List.length_cons,Nat.mul_succ,
      Nat.add_comm]

theorem actual (s : u∈past A P) : u∈A := by
  obtain ⟨_,_,t⟩ := mem.mp s
  exact (SorrelSmallBody.mem.mp t).1

theorem existsOwner (h : Double A) (z : Point n) : ∃ b, b∈own A z := by
  have s := SorrelSmallBody.two h z
  cases g : own A z with
  | nil => rw [g] at s; cases s
  | cons u L => exact ⟨u,List.mem_cons_self⟩

end Ternary.SorrelPatchWord
