import Ternary.LarchPanel10

/-! The two remaining exceptional profiles, and hence a 76-box six-dimensional cover, are impossible. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


theorem ten_bad {L : List (Box 5)} (h : Double L) (e : Exceptional L)
    (s : Xi L 4 = 3) (c : C L 2 = 10) (g : low L ∈ templates) : False := by
  simp only [templates,List.mem_cons,List.not_mem_nil,or_false] at g
  have u := (low_mass L).trans c
  apply rule h e s c
  rcases g with g|g|g|g|g|g|g|g|g|g|g|g|g
  · rw [g] at u; contradiction
  · rw [g]; exact block0
  · rw [g]; exact block1
  · rw [g]; exact block2
  · rw [g]; exact block3
  · rw [g]; exact block4
  · rw [g]; exact block5
  · rw [g]; exact block6
  · rw [g]; exact block7
  · rw [g]; exact block8
  · rw [g]; exact block9
  · rw [g]; exact block10
  · rw [g]; exact block11

theorem none_left (L : List (Box 5)) (h : Double L) : ¬Exceptional L := by
  intro e
  have m := ten_floor h e.1 e.2.1 e.2.2.1
  have t : C L 2 = 10 := by have := e.2.2.2; omega
  obtain ⟨A,u,v,s,g,r⟩ := labelled h e
  exact ten_bad u v s ((r 2).trans t) g

theorem first_five {L : List (Box 5)} (h : Double L) :
    6622 ≤ 128*L.length+181*C L 0+122*C L 1+68*C L 2+24*C L 3 := by
  rw [← Yarrow.price5]
  apply Nat.le_of_not_gt
  intro u
  exact none_left _ h (Zinc.five_left h (Yarrow.seven h u))

theorem six_new {L : List (Box 6)} (h : Double L) : 77 ≤ L.length :=
  Zinc.six_if none_left h

theorem nine_new {L : List (Box 9)} (h : Double L) : 493 ≤ L.length :=
  Zinc.nine_if none_left h

end Ternary.Larch
