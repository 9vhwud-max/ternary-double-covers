import Ternary.YellowlegExtend

/-! Counting arbitrary nonnegative directional weights. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

def loadAt (w : Nat → Nat) : {d : Nat} → G d → Nat
  | 0,_ => 0
  | n+1,h => (if h.1 then w n else 0) + loadAt w h.2

abbrev row (d : Nat) := axes (home d) (face d)
abbrev massAt (d : Nat) (c : Box d) := layer (home d) (face d) c 0

theorem load_step (w : Nat → Nat) (h : G (d+1)) :
    loadAt w h = (if h.1 then w d else 0) + loadAt w h.2 := rfl

theorem petal_co (x h : Bool) :
    co (localBand 0 (.omitOne 0)) (petal x h) = 1 ∧
    li (localBand 0 (.omitOne 0)) (petal x h) = if h then 1 else 0 := by
  revert x h; decide

theorem leaf_mass (x h : G d) : massAt d (leaf x h) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change co (localBand 0 (.omitOne 0)) (petal x.1 h.1) *
      massAt d (leaf x.2 h.2) = 1
    rw [(petal_co _ _).1,ih]

theorem leaf_load (x h : G d) (w : Nat → Nat) :
    score w (home d) (face d) (leaf x h) = loadAt w h := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [score_step,load_step]
    simp only [home,face,leaf,(petal_co _ _).2,ih]
    cases h.1 <;> simp

theorem tag_total (B : List (Box d)) (f : Box d → Nat) :
    Tropicbird.weighted (tag B []) f = total B f := by
  simp [Tropicbird.weighted,tag,Tropicbird.units,total,Function.comp_def]

theorem split_deck (H : Fan d) (R : List (Box d)) (f : Box d → Nat) :
    Tropicbird.weighted (tag (deck H ++ R) []) f =
      f (face d) + total (Lapwing.group d) (fun x => f (leaf x (H x))) +
      total R f := by
  rw [tag_total,join_sum,deck,total_cons,panel,map_sum]

theorem empty_rest {H : Fan d} {R : List (Box d)}
    (t : Double (deck H ++ R)) : total R (massAt d) = 0 := by
  have a := (ledger (ordinary _ t) (corner_reg d)).1
  change Tropicbird.weighted _ (massAt d) = _ at a
  have e : massAt d (face d) = 2^d := by
    rw [massAt,mass_self (corner_reg d),corner_size]
  rw [split_deck,e,corner_size] at a
  simp only [leaf_mass,total_const,Nat.one_mul,group_size] at a
  omega

end Ternary.Yellowleg
