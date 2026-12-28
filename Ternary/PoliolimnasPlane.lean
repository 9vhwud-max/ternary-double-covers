import Ternary.PoliolimnasCounts

/-! The number of full rows and columns in one ternary plane. -/
namespace Ternary.Poliolimnas
open Lower Chart
set_option maxHeartbeats 2830000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
def best (n : Nat) : Nat :=
  if n<3 then 0 else if n<5 then 1 else if n<7 then 2
  else if n=7 then 3 else if n=8 then 4 else 6

def hot (f : Mat) := sq fun i j => high (f i j)
def bars (f : Mat) := tri (fun i => line (f i))+tri (fun j => line (fun i => f i j))

theorem union_le {r c h : Nat} (a : r≤h) (b : c≤h) (e : h≤1) :
    r+c≤h+r*c := by
  by_cases t : r=0
  · rw [t];omega
  have z : r=1 := by omega
  rw [z,Nat.one_mul];omega

theorem plane (f : Mat) :
    3*bars f ≤ hot f + tri (fun i => line (f i))*tri (fun j => line (fun i => f i j)) := by
  let R i := line (f i)
  let C j := line (fun i => f i j)
  have h (i j : Ltr) : R i+C j≤high (f i j)+R i*C j :=
    union_le (under (f i) j) (under (fun i => f i j) i) (unit_high _)
  have t := sq_le h
  rw [sq_add,sq_add] at t
  have a : sq (fun i j => R i*C j)=tri R*tri C := by
    unfold sq
    simp only [mul3]
    simp only [tri,Nat.add_mul]
  rw [a] at t
  change sq (fun i _ => R i)+sq (fun _ j => C j)≤hot f+tri R*tri C at t
  change 3*(tri R+tri C)≤hot f+tri R*tri C
  simp only [sq,tri] at *
  omega

theorem lookup (a b : Fin 4) (t : Fin 10)
    (h : 3*(a.val+b.val)≤t.val+a.val*b.val) : a.val+b.val≤best t.val := by
  revert a b t;decide

theorem hot_cap (f : Mat) : hot f≤9 := sq_le (g:=fun _ _ => 1) (fun _ _ => unit_high _)

theorem bars_le (f : Mat) : bars f≤best (hot f) :=
  lookup ⟨_,Nat.lt_succ_of_le (le3 (g:=fun _ => 1) (fun i => unit_line (f i)))⟩
    ⟨_,Nat.lt_succ_of_le (le3 (g:=fun _ => 1) (fun j => unit_line (fun i => f i j)))⟩
    ⟨_,Nat.lt_succ_of_le (hot_cap f)⟩ (plane f)

end Ternary.Poliolimnas
