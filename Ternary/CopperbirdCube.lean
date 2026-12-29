import Ternary.CopperbirdRigid

/-! The common zero-cost direction rules out ten members on three axes. -/
namespace Ternary.Copperbird
open Lower Chart
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Meadowlark
variable {d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
theorem cap_three {L : List (Box 3)} (h : StarLit L) :
    sumI (width L)+10 ≤ 6*L.length := by
  have p := tariff h [0,0,1,1] (fun n => if n≤1 then 2 else if n=2 then 1 else 0)
    10 50400 (by decide) rfl (by decide +kernel) (by decide +kernel)
  have t := total_le L (fun x => 2+1+pairs x+
    (if pairs x≤1 then 2 else if pairs x=2 then 1 else 0)) (fun _ => 6) (by
      intro x _
      have := pairs_le x
      split <;> first | omega | split <;> omega)
  rw [total_plus,total_const] at t
  rw [widths]
  exact Nat.le_trans (Nat.add_le_add_left p _) t

theorem discount {L : List (Box 3)} (h : StarLit L) (n : L.length≤10) :
    sumI (width L)≤47 := by
  have b (x) (m : x∈L) : pairs x≠3 := by
    intro e
    have w := sumI_mono (full_width (b:=5) (k:=1) (fun _ => two) rigid_two
      (by decide) h m e)
    rw [uniform_sum] at w
    have := cap_three h
    omega
  have p := tariff h [0,0,0,1] (fun k => if k=0 then 3 else if k=1 then 2 else 0)
    6 8400 (by decide) rfl (by decide +kernel) (by decide +kernel)
  have t := total_le L (fun x => 2*(2+1+pairs x)+
    (if pairs x=0 then 3 else if pairs x=1 then 2 else 0)) (fun _ => 10) (by
      intro x m
      have := pairs_le x
      have z := b x m
      split <;> first | omega | split <;> omega)
  rw [total_plus,total_scale,total_const] at t
  have ht : 2*sumI (width L)+6 ≤ 10*L.length := by
    rw [widths]
    exact Nat.le_trans (Nat.add_le_add_left p _) t
  omega

theorem three {L : List (Box 3)} (h : StarLit L) : 11≤L.length := by
  apply Nat.le_of_not_lt
  intro e
  have p := tariff h [0,1] (fun k => if k=0 then 9 else if k=1 then 14 else 18)
    162 8400 (by decide) rfl (by decide +kernel) (by decide +kernel)
  have b (i : Fin 3) : 16≤width L i := by
    apply Nat.le_of_not_lt
    intro u
    have r {x : Box 3} (l : x∈L) := aligned (b:=5) (k:=1) (fun _ => two) rigid_two h (i:=i) (by omega) l
    have t := Nat.le_trans p (total_le _ _ (fun x => 10+4*(1+isPair (axis x i))) (by
      intro x m
      rw [r m]
      split <;> first | omega | split <;> omega))
    rw [total_plus,total_scale,total_const] at t
    change 162 ≤ 10*L.length+4*width L i at t
    omega
  have w := sumI_mono b
  rw [uniform_sum] at w
  have := discount h (by omega)
  omega

end Ternary.Copperbird
