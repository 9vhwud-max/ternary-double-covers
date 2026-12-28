import Ternary.RockjumperLast

/-! Transfer of mark counts through the final probe. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
variable {p : Side → Prop}

theorem sn_mark (w : Window d) (b : Box d) (u : Cut) (a : Side) :
    mark (sn w u) (sn b a) = mark w b * shows u a := by
  unfold mark shows
  rw [sn_vol,Nat.mul_mod,Nat.mod_eq_of_lt]
  have k := Nat.mod_lt (vol w b) (by decide : (0:Nat)<2)
  have j := Nat.mod_lt (overlap u a) (by decide : (0:Nat)<2)
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt_succ k) (Nat.le_of_lt_succ j))

theorem through {X : List (Box (d+1))} {Y : List (Box d)} (h : Tip u p X Y)
    (w : Window d) : hits X (sn w u)=hits Y w := by
  induction h with
  | nil => rfl
  | @cons X Y b a g h ih =>
    unfold hits at ih ⊢
    rw [total_cons,sn_mark,ih]
    split
    · next r => rw [total_cons,r,Nat.mul_one]
    · next r =>
      have s : shows u a=0 := by unfold shows at *; omega
      rw [s,Nat.mul_zero,Nat.zero_add]

theorem no_pair (h : Tip none Pair B A) : A=[] := by
  induction h with
  | nil => rfl
  | cons b a g h ih =>
    obtain ⟨i,rfl⟩ := g
    have k : shows none (.omitOne i)=0 := (by decide : ∀ i, shows none (.omitOne i)=0) i
    simp [ih,k]

end Ternary.Rockjumper
