import Ternary.DrakeBound

/-! Compare an exact pair entry on two different five-dimensional sections. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
noncomputable def drop (i j : Fin 6) : Fin 5 :=
  if h : i≠j then Classical.choose (keep i j h) else 0

theorem kept (h : i≠j) : Keeps i j (drop i j) := by
  rw [drop,dite_eq_left h]
  exact Classical.choose_spec (keep i j h)

theorem apart (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    drop i j ≠ drop i k := Zinc.separate (kept ij) (kept ik) jk

noncomputable def edge (A : List (Box 6)) (i j k : Fin 6) (v : Z) :=
  Xij (restrictList A i v) (drop i j) (drop i k)

theorem flip (A : List (Box 6)) (i j k : Fin 6) (v : Z) :
    edge A i j k v = edge A i k j v := Xij_symm _ _ _

theorem line (A : List (Box 6)) (ij : i≠j) (v : Z) :
    Xi (restrictList A i v) (drop i j) = Y A i j v :=
  (Zinc.one_eq A v ij (kept ij)).symm

theorem edges (A : List (Box 6)) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    sum3 (edge A i j k) = Xij A j k+2*tri A i j k :=
  (Zinc.cell_eq A (kept ij) (kept ik) jk).trans (Spruce.triple_balance A ij ik jk)

theorem edge_cap (A : List (Box 6)) (ij : i≠j) (ik : i≠k) (jk : j≠k) (v : Z) :
    edge A i j k v ≤ Xij A j k+tri A i j k :=
  Spruce.triple_cap A (kept ij) (kept ik) jk v

theorem pass (A : List (Box 6)) (ij : i≠j) (ik : i≠k) (jk : j≠k) (v w : Z) :
    Y (restrictList A i v) (drop i j) (drop i k) w ≤
      Y A i k v + Xij A j k + edge A j i k w := by
  rw [←line A ik]
  exact Spruce.cross_charge A (kept ij) (kept ik) (kept ij.symm) (kept jk) ik jk v w

end Ternary.Egret
