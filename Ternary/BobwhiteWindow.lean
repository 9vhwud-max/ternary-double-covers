import Ternary.BobwhiteGrid

/-! Transfer to the three cuts at the same marked-window neighbourhood. -/
namespace Ternary.Bobwhite
open Lower Chart
set_option maxHeartbeats 6300000
set_option maxRecDepth 6306

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}


/-- The number of empty cells on the same two-axis page. -/
def blanks (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  lineSum i (fun w => lineSum j (fun t => bit (halfAt L t) 0) w) v

def payAt (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  entry (halfAt L v) (mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j) (loadAt L v k%2) (Xantus.balanced L v k) +
    spread (loadAt L v k) (mass L v k i) (mass L v k j)

variable {V : Chart3 d}

theorem mapped (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    payAt L (V a b c) i j k=offer (marks L V) a b c := by
  rw [payAt,balance_marking h]
  simp only [blanks,Dunnock.mass,loadAt,lineSum,h.first,h.second,h.third]
  rfl

theorem mapped_side (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => payAt L (V a b c) i j k)=sideSum (marks L V) := by
  simp only [mapped h]
  rfl

theorem mapped_all (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => cycle3 (payAt L (V a b c)) i j k)=allSum (marks L V) := by
  have e (f : Weight d) : volume3 (fun a b c => f (V a b c))=
      volume3 (fun a b c => f (shift V a b c)) :=
    (volume_rotate (fun a b c => f (V a b c))).symm
  have f (p : Weight d) : volume3 (fun a b c => p (shift V a b c))=
      volume3 (fun a b c => p (shift (shift V) a b c)) :=
    (volume_rotate (fun a b c => p (shift V a b c))).symm
  unfold cycle3
  rw [volume_add,volume_add,mapped_side h,e (fun w => payAt L w j k i),mapped_side h.rotate,
    e (fun w => payAt L w k i j),f (fun w => payAt L w k i j),mapped_side h.rotate.rotate]
  rfl

theorem distinct (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    3*sumOn i j k (fun _ => fund) v ≤ sumOn i j k (fun w => cycle3 (payAt L w) i j k) v := by
  have hu := all_grids (h.real hi hj hk ij ik jk)
  unfold sumOn
  rw [mapped_all (marking_tile v ij ik jk)]
  have t : 3*volume3 (fun _ _ _ => fund)=81*fund := by decide +kernel
  rw [t]
  change 81*fund ≤ allSum (marks L (tile v i j k)) at hu
  exact hu

end Ternary.Bobwhite
