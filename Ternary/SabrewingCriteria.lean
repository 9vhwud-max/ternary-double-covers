import Ternary.SabrewingWeighted

/-! Each edge in a triangle deletion certificate now costs at most one. -/
namespace Ternary.Sabrewing
open Lower Chart
set_option maxHeartbeats 3820000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut Scrubwren
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p : Box d → Box d → Nat} {k : Nat}

theorem certificate (h : Double L) (price : TrianglePrice L k p) (pos : 0 < k)
    (cheap : k*(2^d*CometInd.edges L+2*isolated L) + budgetCap p L ≤
      4*k*(2^d*L.length) + 4*k*pairsSaved L) : 2^d ≤ L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 5 by decide) pos)
  rw [←Nat.mul_pow,show 2*2=4 by rfl]
  have a := weighted h price
  rw [Nat.mul_add (2^d)] at a
  grind

theorem deletion (h : Double L) (price : TrianglePrice L k p) (pos : 0 < k)
    (cheap : k*CometInd.edges L + budget p L ≤ 3*k*L.length) : 2^d ≤ L.length := by
  apply certificate h price pos
  have a := Nat.mul_le_mul_left (2^d) cheap
  have b := congrArg (k * ·) (marksTotal h)
  have c := (modest p L).1
  grind

theorem uniform (h : Double L) :
    15*4^d + 18*pairsSaved L + 3*excess L ≤
      2^d*(4*CometInd.edges L+6*L.length) := by
  let w : Box d → Box d → Nat := fun _ _ => 1
  have a : TrianglePrice L 3 w := ⟨fun _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by exact Nat.le_refl _⟩
  have t := weighted h a
  have b := (modest w L).1
  have e : budget w L=CometInd.edges L := by simp [budget,w,CometInd.edges]
  rw [e] at b
  have f := marksTotal h
  grind

end Ternary.Sabrewing
