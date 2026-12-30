import Ternary.XenicusSquare

/-! The ranks that use a prescribed direction. -/
namespace Ternary.Sapayoa
open Lower Chart
set_option maxHeartbeats 5570000
set_option maxRecDepth 5576

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus

def through (L : List (Box d)) (i : Fin d) (k : Nat) :=
  total L (fun x => if pairs x=k then isPair (axis x i) else 0)

theorem through_le (L : List (Box d)) (i : Fin d) (k : Nat) :
    through L i k ≤ C L k := by
  apply total_le
  intro x _
  have u : isPair (axis x i)≤1 := by cases axis x i <;> simp [isPair]
  split <;> omega

theorem through_one (L : List (Box d)) (i : Fin d) : through L i 1=Xi L i := rfl

theorem through_full (B : List (Box (d+1))) (i : Fin (d+1)) :
    through B i (d+1)=C B (d+1) := by
  apply congrArg (total B)
  funext x
  have v := pairs_shrink x i
  have l := pairs_le (shrink x i)
  have p : isPair (axis x i)≤1 := by cases axis x i <;> simp [isPair]
  split <;> omega

theorem across (B : List (Box (d+1))) (i : Fin (d+1)) (k : Nat) :
    sum3 (fun v => C (restrictList B i v) k)+through B i k=C B k+2*through B i (k+1) := by
  rw [per_axis]
  simp only [through,C,← total_scale,← total_plus]
  apply congrArg (total B)
  funext x
  rw [pairs_shrink x i]
  cases axis x i <;> simp only [isPair] <;> grind

theorem single_cap (B : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (k : Nat) :
    C (restrictList B i v) k+through B i k≤C B k+through B i (k+1) := by
  simp only [C,through,restrict_total,←total_plus]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  have h : (axis x i).hit v=0 ∨ (axis x i).hit v=1 := by
    cases axis x i <;> simp only [Side.hit] <;> split <;> omega
  cases e : axis x i <;> simp only [e,isPair] at h ⊢ <;> grind

end Ternary.Sapayoa
