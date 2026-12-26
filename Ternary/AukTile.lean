import Ternary.AukLinked

/-! Ordered coordinate charts on ternary sections. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k : Fin d} {x y z : Ink}

def tile (c : Window d) (i j k : Fin d) (x y z : Ink) :=
  child (child (child c k z) j y) i x

theorem inside (v : Window d) (i j k : Fin d) (x y z : Ink) :
    shares [i,j,k] v (tile v i j k x y z) :=
  (((same [i,j,k] v).update (i:=k) (by simp) _).update (i:=j) (by simp) _).update
    (i:=i) (by simp) _

theorem home (hi : axis c i=some x) (hj : axis c j=some y) (hk : axis c k=some z) :
    tile c i j k x y z=c := by
  simp only [tile,child,←hi,←hj,←hk,put_back]

theorem read_tile (ij : i≠j) (ik : i≠k) (jk : j≠k) (v : Window d) (x y z : Ink) :
    axis (tile v i j k x y z) i=some x ∧ axis (tile v i j k x y z) j=some y ∧
    axis (tile v i j k x y z) k=some z := by
  simp only [tile,child,axis_put_self,axis_put_other _ i j _ ij,axis_put_other _ i k _ ik,
    axis_put_other _ j k _ jk,and_self]

theorem tile_i (a : Ink) :
    child (tile c i j k x y z) i a = tile c i j k a y z := by
  unfold tile child; rw [put_twice]

theorem tile_j (ij : i≠j) (a : Ink) :
    child (tile c i j k x y z) j a = tile c i j k x a z := by
  unfold tile child; rw [put_comm _ i j _ _ ij,put_twice]

theorem tile_k (ik : i≠k) (jk : j≠k) (a : Ink) :
    child (tile c i j k x y z) k a = tile c i j k x y a := by
  unfold tile child; rw [put_comm _ i k _ _ ik,put_comm _ j k _ _ jk,put_twice]

def Firm (L : List (Box d)) (I : List (Fin d)) (c : Window d) :=
  (∀ i∈I, Clean L I c i) ∧ (∀ v, shares I c v → countAt L v ≤ 2)

def half (L : List (Box d)) (c : Window d) (i j k : Fin d) : Map3 :=
  fun x y z => countAt L (tile c i j k x y z) / 2

theorem actual (h : Double L) (v : Window d) (i j k : Fin d) (x y z : Ink) :
    countAt L (tile v i j k x y z)=2*half L v i j k x y z := by
  have he := even_units h (tile v i j k x y z)
  unfold half countAt; omega

end Ternary.Auk
