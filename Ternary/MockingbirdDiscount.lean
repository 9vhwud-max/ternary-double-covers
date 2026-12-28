import Ternary.GoldfinchWidth

/-! A discounted line price without a point-free hypothesis. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A proposed direction on which no point survives after
one more specified cut is no help with the odd-column bill. -/
theorem discount (h : Double L) (n : j≠t) (l : Letter)
    (z : Sora.points L j t l v=0) :
    6+2*Y L j t l ≤ 3*Myrtle.sources L j l + 2*C (restrictList L j l) 1 := by
  have m := Myrtle.points_sum L n l
  have a := Myrtle.child_cost h j l
  by_cases k : Myrtle.sources L j l=0
  · obtain ⟨b,c,i,o,p⟩ := Sora.other v
    rw [Sora.perm3 _ i o p,z] at m
    have y : Y L j t l % 2=0 := by
      have := Hazel.inner_cap L n l b; have := Hazel.inner_cap L n l c
      have := Sora.cut_mod h n l b
      omega
    obtain ⟨x,hx⟩ := find_odd (fun i => Y L j i l) (Hazel.zero_odd h k)
    have r : x≠t := by intro g; subst t; omega
    have := a.2.2 k x
    have e : Y L j x l+Y L j t l≤C (restrictList L j l) 1 :=
      Nat.le_trans (Avocet.two_terms (fun i => Y L j i l) r) (Nat.le_of_eq (sumY L j l))
    omega
  have y : Y L j t l≤C (restrictList L j l) 1 :=
    Nat.le_trans (sumI_ge (fun i => Y L j i l) t) (Nat.le_of_eq (sumY L j l))
  omega

theorem bill_j (h : Double L) (f : Slot L true t j s v)
    (e : Six s t j a b c) :
    18+4*Xij L j t≤3*C L 0+6*Xi L j+2*nGap L j 1+4*nPair L j 2 := by
  have n : j≠t := e.2.2.2.2.2.1.symm
  have g (l : Letter) := discount h n l (no_point f (cycleSix e) l)
  have i := Y_sum L j t n
  have y := transfer L j 1
  have q := Myrtle.source_sum L j
  have := g 0; have := g 1; have := g 2
  unfold sum3 at q i
  unfold faceSum at y
  rw [show (1:Nat)+1=2 from rfl] at y
  omega

end Ternary.Mockingbird
