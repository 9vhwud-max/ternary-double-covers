import Ternary.ShrikeSpark

/-! Charge each exposed corner to an opposite good edge, in both orders. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Check (face turns shut)

noncomputable def expense (L : List (Box d)) (b : Box d) (c : Window d) (i j : Fin d) :=
  (2*lost L c i)*(1-good L c j) + signal L b (flip b c i) i j

private theorem redeem (h : Double L) (b : Box d) (c : Window d) (i j : Fin d)
    (g : good L (flip b c j) i = 1) (g' : good L (flip b c i) j = 1) (e : units L (put c i none) ≠ [])
    (z : good L c j = 0) : 2 ≤ expense L b (flip b c j) i j := by
  have hn : 2 ≤ (units L (put c i none)).length := by
    have := even_units h (put c i none)
    have := List.length_pos_iff.mpr e
    omega
  have he : used L (flip b (flip b c j) i) i = used L (flip b c j) i := by
    rw [used,used,good_flip]
    simp only [Chart.flip,put_twice]
  have hg : good L (flip b (flip b c j) i) j = 1 := by
    rw [flip_comm,good_flip,g']
  have hm : put (flip b (flip b (flip b c j) i) j) i none = put c i none := by
    rw [flip_comm b c j i,flip_back,Chart.flip,put_twice]
  have hu := split_fee L (flip b c j) i
  have := Nat.mul_le_mul_left (used L (flip b c j) i) hn
  rw [expense,good_flip,z,signal,he,hg,hm]
  simp only [Nat.sub_zero,Nat.mul_one]
  omega

private theorem axis_pair (hb : b ∈ units L c) (i j : Fin d)
    (g : good L (flip b c j) i = 1) : pairDir b i = 1 := by
  obtain ⟨hL,hv⟩ := List.mem_filter.mp hb
  have hx : b ∈ units L (flip b c j) := List.mem_filter.mpr ⟨hL,by rw [vol_flip]; exact hv⟩
  have := good_pair b _ i hx
  rw [g,pairDir] at this
  unfold pairDir
  cases e : axis b i <;> simp [e,isPair] at this ⊢

private theorem pay_face (h : Double L) (hb : b ∈ units L c)
    (hn : (units L c).length = 2) (i j : Fin d) :
    2*face b L c i j ≤
      expense L b (flip b c j) i j + expense L b (flip b c i) j i := by
  unfold face shut
  by_cases hi : good L c i = 0
  · by_cases hj : good L c j = 0
    · by_cases ei : good L (flip b c i) j = 0
      · simp [ei]
      by_cases ej : good L (flip b c j) i = 0
      · simp [ej]
      have ni : good L (flip b c i) j = 1 := by have := good_bit L (flip b c i) j; omega
      have nj : good L (flip b c j) i = 1 := by have := good_bit L (flip b c j) i; omega
      rw [hi,hj,ni,nj]
      rcases exposed h hb hn (axis_pair hb i j nj) (axis_pair hb j i ni) hi hj ni nj with t|t
      · have := redeem h b c i j nj ni t hj; omega
      · have := redeem h b c j i ni nj t hi; omega
    · simp [show 1-good L c j=0 by omega]
  · simp [show 1-good L c i=0 by omega]

def light (L : List (Box d)) (b : Box d) (c : Window d) :=
  if (units L c).length = 2 then turns b L c else 0

theorem two_directions (h : Double L) (hb : b ∈ units L c) :
    2*light L b c ≤ sq b (fun i j => expense L b (flip b c j) i j) +
      sq b (fun i j => expense L b (flip b c i) j i) := by
  unfold light
  split
  · next hn =>
    simp only [turns,sq,←ps_plus,←ps_left]
    apply ps_mono; intro i
    apply ps_mono; intro j
    exact pay_face h hb hn i j
  · simp

end Ternary.Shrike
