import Ternary.MockingbirdDiscount

/-! With only three minima even a single saturated stripe is too expensive at a shared hole. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem tight_front (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (e : Six s t j a b c) :
    141≤P L s t j ∧ 8≤C L 6 ∧ C L 5+2*C L 6≤28 := by
  have p := Goldfinch.three_marks h m
  rw [e.sum] at p
  have := count_cost h s; have := count_cost h t; have := count_cost h j
  have := raised h d e
  have := widths e L
  have := (Goldfinch.mass m e).2.1
  have := (floor753 h m).1
  have w := Curlew.six L h
  change Skylark.W L+25≤10*L.length at w
  have k := (Chough.limit h).1
  unfold account at k
  omega

theorem cost35 (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (e : Six s t j a b c) :
    35+total L (small s t j)≤2*total L (core s t j)+total L (leak s t j) := by
  have := tight_front h m d e
  have := (Goldfinch.mass m e).2.1
  have := ledger d e
  omega

theorem shared_limit (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (n : u≠α) (k : weak L s t j u v w=1)
    (e : Six s t j a b c) : total L (core s t j)≤15 := by
  have := cost35 h m d e
  have := reserve h m d f
  have := missed h (d u n) f k
  have := Killdeer.not_full h m d f n k e
  have t₀ : total L (away s t j v)≤3 := by omega
  have p (l : Letter) : total L (stripe s t j a l)≤5 := by
    have := common_z h d f e l
    by_cases r : total L (stripe s t j a l)=6
    · obtain ⟨β,γ,g⟩ := shared_core h d f e l
      have := stripe_pay h e g r v
      have b : cutFee L a l (away s t j v)≤total L (away s t j v) := by
        apply total_le
        intro x _
        rcases hit_cases x a l with w|w <;> unfold ht at w <;> simp [w]
      omega
    omega
  rw [split_core e]
  exact sum_bound (g:=fun _ => 5) p

end Ternary.Mockingbird
