import Ternary.GoldwingCount

/-! From profile sizes to the binary row obstruction. -/
namespace Ternary.Goldwing
open Cycle Lift
set_option maxHeartbeats 6690000
set_option maxRecDepth 6696

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird

def Large (d s i j k : Nat) :=
  i+j+k=d ∧ Rich i j k ∧ s < ways d i j k

theorem left {d s i j k : Nat} (v : Large d s i j k) : Large d s j i k := by
  unfold Large at v ⊢
  rw [←swap_left d i j k]
  unfold Rich at *
  omega

theorem right {d s i j k : Nat} (v : Large d s i j k) : Large d s i k j := by
  unfold Large at v ⊢
  rw [←swap_right d i j k]
  unfold Rich at *
  omega

theorem entry {d i j k : Nat} {L : List Tile} (v : LowCorners d L)
    (u : Large d (L.map specialCost).sum i j k) : value d L i j k = 2 :=
  equation v u.1 u.2.1 u.2.2

theorem saturated_rows {d i j k : Nat} {L : List Tile} (v : LowCorners d L)
    (u : Large d (L.map specialCost).sum i j k) :
    Saturated (line d L i) (line d L j) (line d L k) :=
  ⟨entry v u,entry v (right u),entry v (left u),entry v (right (left u)),
    entry v (left (right u)),entry v (left (right (left u)))⟩

theorem four {d a b c h j e f : Nat} {L : List Tile} (v : LowCorners d L)
    (r : h+j=d) (u : Large d (L.map specialCost).sum a a b)
    (w : Large d (L.map specialCost).sum b b c)
    (p : Large d (L.map specialCost).sum a h e)
    (q : Large d (L.map specialCost).sum a j f) : False := by
  have m := u.1
  have n := w.1
  exact obstruction (binary v (by omega : a≤d)) (binary v (by omega : b≤d))
    (binary v (by omega : c≤d)) (binary v (by omega : h≤d)) (binary v (by omega : j≤d))
    (opposite v r) (saturated_rows v u) (saturated_rows v w)
    (saturated_rows v p) (saturated_rows v q)

end Ternary.Goldwing
