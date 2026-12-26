import Ternary.GannetFixed

/-! Equality in the large-face correction in every dimension at least two. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


theorem large_app (A B : List (Box d)) (r : Point d) :
    big (tag [] (A++B)) r = big (tag [] A) r + big (tag [] B) r := by
  simp [big,tag,total]

theorem large_layer (B : List (Box d)) (r : Point d) {s : Side} (hs : s≠.one 0) :
    big (tag [] (layer s B)) (start r) = big (tag [] B) r := by
  simp [layer,big,tag,total,List.map_map,Function.comp_def,high,Root.agreement,prefixSide,start,hs]

theorem wheels_big (n : Nat) :
    big (tag [] (wheels n)) (origin n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wheels,origin,large_app,large_layer _ _ (by decide),large_layer _ _ (by decide),
        ih,Nat.pow_succ]
    omega

/-- The coefficient of the large-face correction is sharp, already
for partitions, in every dimension at least two. -/
theorem wheels_sharp (n : Nat) :
    DawnMix.Mixed [] (wheels n) ∧ Coherent (tag [] (wheels n)) (origin n) ∧
    big (tag [] (wheels n)) (origin n) = 2^n ∧
    2^(n+2) + big (tag [] (wheels n)) (origin n) = (wheels n).length := by
  refine ⟨?_,fixed_coherent (wheels_fixed n),wheels_big n,?_⟩
  · intro x
    rw [wheels_tally]; rfl
  · rw [wheels_big,wheels_len,Nat.pow_add]
    omega

end Ternary.Gannet
