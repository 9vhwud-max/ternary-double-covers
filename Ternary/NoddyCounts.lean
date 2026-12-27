import Ternary.NoddyTable

/-! Letter counts lose at least the price on each target. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem keeps (L : List (Box (d+1))) (i) (v : Fin 3) (j : Fin d) :
    singlesAt (restrictList L i v) j =
    total L (fun b => (axis b i).hit v * Hawfinch.unit (axis b (old i j))) := by
  simp only [singlesAt,restrict_total,old_box]

theorem letter_cap (L : List (Box (d+1))) (i) (v : Fin 3) (j : Fin d) :
    singlesAt (restrictList L i v) j + tickets L (old i j) i v ≤ singlesAt L (old i j) := by
  rw [keeps,tickets,singlesAt,←total_plus]
  apply total_le
  intro b _
  by_cases m : axis b i=.omitOne v
  · rw [m,ite_eq_left rfl,show (Side.omitOne v).hit v=0 by
      exact (by decide : ∀ u, (Side.omitOne u).hit u=0) v]
    simp
  rw [ite_eq_right m,Nat.mul_zero,Nat.add_zero]
  rcases Goldcrest.side01 (axis b i) v with z|z <;> simp [z]

theorem letter_sum (L : List (Box (d+1))) (i) (j : Fin d) :
    sum3 (fun v => singlesAt (restrictList L i v) j) ≤ 2*singlesAt L (old i j) := by
  simp only [sum3,keeps,←total_plus]
  rw [singlesAt,←scale_list]
  apply total_le
  intro b _
  have g : ∀ s : Side, s.hit 0+s.hit 1+s.hit 2≤2 := by
    intro s;cases s <;> rename_i u <;> revert u <;> decide +kernel
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (g _)

theorem row_at (L : List (Box (d+1))) (i) (v : Fin 3) (j : Fin d) :
    singlesAt (restrictList L i v) j + fee L i (old i j) ≤ singlesAt L (old i j) := by
  have := letter_cap L i v j
  unfold fee
  have e : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) v
  rcases e with rfl|rfl|rfl <;> omega

end Ternary.Noddy
