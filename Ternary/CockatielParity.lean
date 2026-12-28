import Ternary.CockatielCorridor

/-! Reversing a missing line direction in a point-free cut. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Reversing a point-free cut with a missing direction forces even counts. -/
theorem transpose_even {n : Nat} {A : List (Box n)} {p q : Fin n} (h : Double A)
    (a : C A 0=0) (pq : p≠q) (x : Xi A q=0)
    (u : Letter) (e : Myrtle.sources A p u=0) (y : Y A p q u=0) (v : Letter) :
    Y A q p v%2=0 := by
  have g : Myrtle.sources A q v=0 := by
    have := Sora.sum3ge (Myrtle.sources A q) v
    rw [Myrtle.source_sum,a,x] at this; omega
  have b := Hazel.inner_cap A pq u v
  rw [Petrel.points_flip] at b
  obtain ⟨w,l,r,t,k⟩ := Sora.other u
  have a₀ := Myrtle.points_sum A pq.symm v
  rw [Sora.perm3 _ r t k] at a₀
  have := Hazel.inner_cap A pq.symm v w
  have := Hazel.inner_cap A pq.symm v l
  have := Sora.point_even h pq.symm v l
  omega

theorem off_centre (h : Double L) (A : C L 0=0) (f : Frame L s u a b c t j)
    (si : s≠i) (ci : c≠i) (x : Xi L i=0) (v : Letter) :
    Y L i s v%2=0 := by
  have z := minimum_ranks (restrict_double h s u) f.minimum
  have g : Myrtle.sources L s u=C (restrictList L s u) 0 := by
    unfold Myrtle.sources C
    rw [restrict_total]
    apply Sora.same; intro b _
    rw [pairs_shrink b s]
    unfold Sora.wide Sora.touch
    grind
  have q := Sora.sum_two_le (fun r => Y L s r u) ci
  rw [sumY,Violet.y_center f] at q
  exact transpose_even h A si x u (by omega) (by omega) v

theorem small_even (h : Double L) (A : C L 0=0) (st : s≠t)
    (p : Xi L s=0) (q : Xi L t+Xij L s t≤2) (v : Letter) :
    Y L s t v%2=0 := by
  have := Y_ne_one h A s p t v
  have := Y_cap L s t st v
  omega

theorem not_single (h : Double L) (A : C L 0=0) (st : s≠t)
    (p : Xi L s=0) (q : Xi L t=0) : Xij L s t≠1 := by
  intro z
  have w (v : Letter) : Y L s t v=0 := by
    have := Y_ne_one h A s p t v
    have := Y_cap L s t st v; omega
  have := Y_sum L s t st
  rw [sum3,w,w,w] at this; omega

end Ternary.Cockatiel
