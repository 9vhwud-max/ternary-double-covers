import Ternary.FruitcrowPlanes

/-! Restricting singleton and pair rows at a chosen coordinate. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

theorem at_fixed {a} (h : Single L a) (w : Window d) :
    firstBit L (some a,w)=firstBit L (none,w) := by
  have x := single_sum h (some a) w
  have y := single_sum h none w
  have z : overlap (some a) (.one a)=overlap none (.one a) :=
    (by decide : ∀ v, overlap (some v) (.one v)=overlap none (.one v)) a
  rw [z] at x
  exact congrArg low (x.trans y.symm)

theorem parallel (h : DoubleSide L) (w : Window d) :
    firstBit L (some 0,w)+firstBit L (some 1,w)+firstBit L (some 2,w)≤2 := by
  have t : firstBit L (none,w)=0 := by
    unfold firstBit sheet low;rw [double_sum h];omega
  have e := sum_even L w
  simp only [Greylag.four,cut_def,t] at e
  have := digit L (some 0,w);have := digit L (some 1,w);have := digit L (some 2,w)
  omega

theorem row_pair {L : List (Box (d+2))} (h : DoubleSide (Row L)) (u) : DoubleSide (crop u L) :=
  fun b m => h b (crop_row L u m)

theorem row_fixed {L : List (Box (d+2))} {a} (h : Single (Row L) a) (u) : Single (crop u L) a :=
  fun b m => h b (crop_row L u m)

theorem tail_subset {L : List (Box (d+2))} (u : Cut) : Row (crop u L) ⊆ Row (Row L) := by
  intro b m;obtain ⟨c,q,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (crop_row L u q)

theorem on_cut (L : List (Box (d+1))) (u) (w : Window d) :
    firstBit L (u,w)=firstBit (crop u L) w := congrFun (low_child L u) w

end Ternary.Fruitcrow
