import Ternary.LobeliaBoundariesPay

/-! Cycle through the three cuts on the same field. -/
namespace Ternary.LobeliaBoundaries
open Cycle Lift
set_option maxHeartbeats 17070000
set_option maxRecDepth 17076

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
variable {V : Chart3 d}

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

end Ternary.LobeliaBoundaries
