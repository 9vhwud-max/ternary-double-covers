import Ternary.AuroraDenseFinal

/-! For the four symbols on any one axis a side marks the two ends of an
edge. Besides the four single-vertex cuts we use the three two-vertex cuts.
Their crossing numbers cannot be rounded independently. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


def across (s : Side) (a : Fin 3) := (overlap none s + overlap (some a) s) % 2

def branch (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :=
  (L.filter fun b => decide (across (axis b i) a = 1)).map (fun b => shrink b i)

theorem branch_count (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (y : Window n) :
    count (branch L i a) y % 2 =
      (count L (extendAt y i none) + count L (extendAt y i (some a))) % 2 := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    unfold branch count at ih ⊢
    have t (v : Nat) : ((overlap none (axis b i) + overlap (some a) (axis b i)) * v) % 2 =
        (if across (axis b i) a = 1 then v%2 else 0) := by
      rw [Nat.mul_mod,←across]
      cases h : across (axis b i) a with
      | zero => simp
      | succ k =>
        have : k = 0 := by unfold across at h; omega
        simp [this]
    specialize t (vol y (shrink b i))
    rw [Nat.add_mul] at t
    by_cases e : across (axis b i) a = 1 <;>
      simp [e,total_cons,oddHit,oddSlice_vol] at t ih ⊢ <;> omega

theorem branch_sizes (L : List (Box (n+1))) (i : Fin (n+1)) :
    sum3 (fun a => (branch L i a).length) = 2 * L.length := by
  have he (s : Side) : sum3 (fun a => if across s a = 1 then 1 else 0) = 2 := by
    cases s with
    | one v | omitOne v => revert v; decide
  have add (b : Box (n+1)) (l : List (Box (n+1))) (a : Fin 3) :
      (branch (b::l) i a).length =
        (if across (axis b i) a = 1 then 1 else 0) + (branch l i a).length := by
    by_cases e : across (axis b i) a = 1 <;> simp [branch,e,Nat.add_comm]
  induction L with
  | nil => rfl
  | cons b l ih =>
    have := he (axis b i)
    simp only [sum3,add,List.length_cons] at ih this ⊢
    omega

theorem linked (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :
    (branch L i a).length % 2 =
      ((oddSlice L i none).length + (oddSlice L i (some a)).length) % 2 := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    unfold branch oddSlice at ih ⊢
    rcases overlap_cases none (axis b i) with e|e|e <;>
      rcases overlap_cases (some a) (axis b i) with f|f|f <;>
      simp [across,e,f] at ih ⊢ <;> omega

end Ternary.BeaconCut
