import Ternary.BalanceSplitDescent

/-! The sharp three-halves bound needs balance only on the full columns. -/
namespace Ternary.BalanceSplit
open Cycle Lift
set_option maxHeartbeats 8130000
set_option maxRecDepth 8136

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)
open TagCore (Matches CoreCap)
open TagLift (Selection free bonus Lifts promote)
open Bronzejay (Atlas Six Twice pair_only)
open TagCrowd (number)
theorem sharp {W : Atlas d} {L : List (Box d)} (p : TagSix.Inside L W)
    (h : TagSix.Balanced L W) (c : Double L) :
    3*2^d≤2*L.length := by
  induction d with
  | zero => exact all_full p h c (fun i => Fin.elim0 i)
  | succ d ih =>
    by_cases e : ∃ i, ¬Full L i
    · obtain ⟨i,m⟩ := e
      obtain ⟨a,u⟩ := absent m
      have b (x : Hue) : 3*2^d≤2*(restrictList L i x).length := by
        obtain ⟨V,v,g⟩ := descend p h i x
        exact ih v g (restrict_double c i x)
      have k := Nat.add_le_add (b (alt a false)) (b (alt a true))
      rw [←Nat.mul_add 2,TagRemoval.exact_sum u] at k
      rw [Nat.pow_succ]
      omega
    exact all_full p h c (fun i => Classical.byContradiction fun m => e ⟨i,m⟩)

theorem sparse_impossible {W : Atlas d} {L : List (Box d)} (p : TagSix.Inside L W)
    (c : Double L) (m : 2*L.length<3*2^d) :
    ∃ i, Full L i ∧ ∃ a, TagSix.Rare W i a := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_gt m
  apply sharp p _ c
  intro i f a
  apply Classical.byContradiction
  intro n
  exact z ⟨i,f,a,fun u v x y => Classical.byContradiction fun e => n ⟨u,v,e,x,y⟩⟩

end Ternary.BalanceSplit
