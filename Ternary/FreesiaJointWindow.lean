import Ternary.FreesiaJointAxis

/-! Sum over axes and then over pairs in the same window. -/
namespace Ternary.FreesiaJoint
open Cycle Lift
set_option maxHeartbeats 17410000
set_option maxRecDepth 17416

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
theorem window_cut (h : Double L) (c : Window d) :
    countAt L c * degree L c ≤
      FreesiaScale.cost (countAt L c) * spreadAt L c + degree L c := by
  have e := total_le (dirs d) _ _ (fun i _ => axis_cut h c i)
  rw [total_scale,total_plus,dir_sum (tick L c)] at e
  have p := cap_pairs (units L c) (fun a b => spanAt L c (a,b))
    (n:=spreadAt L c) (fun a ha b hb =>
      peak_le (spanAt L c) ((product_mem a b _ _).mpr ⟨ha,hb⟩))
  have z := swap_pairs (units L c) (dirs d) (fun a b i => test (Varies L c a b i))
  change forward (fun a b => spanAt L c (a,b)) (units L c) =
    total (dirs d) (crossAt L c) at z
  rw [z] at p
  exact Nat.le_trans e (Nat.add_le_add_right p _)

end Ternary.FreesiaJoint
