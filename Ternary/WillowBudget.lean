import Ternary.WillowPrice

/-! Charge the unpaid column of a three-by-two arrangement. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j : I} {v w : Letter}

theorem full_price (ne : v ≠ w) (L : List (Box 6)) (s t j : I) :
    2*(depth L s + depth L t + 2*depth L j) +
      2*(total L (fun x => (1+bit x t) * livePin s t j x)) +
      2*(cutFee L t v (fee high t s j)+cutFee L t w (fee high t s j)) ≤
    8*L.length + total L (fun x => (1+bit x s) * fee pay s t j x) +
      2*(cutFee L t v (fee bad t s j)+cutFee L t w (fee bad t s j)) := by
  simp only [depth_eq,cutFee,← total_const,← total_scale,← total_plus]
  apply total_le; intro x _
  simp only [← Nat.add_mul,fee,livePin,Nat.add_comm (bit x t) (bit x s)]
  obtain ⟨a,b⟩ := letter_mass ne (axis x t)
  exact price_one (pairs x-(bit x s+bit x t)) (bitTwo x s) (bitTwo x t) (bitTwo x j) a b

/-- Unlike a six-section average, this includes a charge inferred in the
missing column rather than using any optimality of that column. -/
theorem cross_price (h : Double L) (ne : v ≠ w)
    (p : ∀ u, Place L s u t (.main j))
    (x : Place L t v s (.main j)) (y : Place L t w s (.main j)) :
    depth L s + depth L t + 2*depth L j ≤ 4*L.length+174 := by
  have k := full_price ne L s t j
  have m := pin_lower h ne p x y
  rw [cut_full (fun u => evaluate_main (p u) pay),
      evaluate_main x high,evaluate_main y high,evaluate_main x bad,evaluate_main y bad,
      show evaluate pay=138 by rfl,show evaluate high=6 by rfl,
      show evaluate bad=0 by rfl] at k
  omega

theorem not_full (h : Double L) (hs : Full L s) (ne : s≠t) (m : L.length ≤ 80) :
    124 ≤ depth L t := by
  obtain ⟨a,b⟩ := depth_min h t
  by_cases e : depth L t=123
  · have := (two_full h hs (b.mp e) ne).1; omega
  omega

theorem joint_main (h : Double L) (ne : v ≠ w) (hs : Full L s) (st : s ≠ t)
    (p : ∀ u, Place L s u t (.main j))
    (x : Place L t v s (.main j)) (y : Place L t w s (.main j)) :
    81 ≤ L.length := by
  have b := cross_price h ne p x y
  have c := (depth_min h s).1
  have d := (p 0).link h 0
  simp only [sees] at d
  by_cases a : L.length ≤ 80
  · have := not_full h hs st a
    have := not_full h hs d.2.2.1 a
    omega
  omega

end Ternary.Willow
