import Ternary.CedarWalk

/-! Three of the last five exceptional profiles are impossible, including the all-67 case. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def withHub (d : Bits) := walk [0,1,2,3] (extend 4 d)

private def roots0 : List Bits :=
  [(0,0,2,2,0,0)]

private theorem fail0 : (roots0.any withHub) = false := by decide +kernel

private def roots1 : List Bits :=
  [(0,4,0,0,4,0)]

private theorem fail1 : (roots1.any withHub) = false := by decide +kernel

private def roots2 : List Bits :=
  [(4,0,0,0,0,4)]

private theorem fail2 : (roots2.any withHub) = false := by decide +kernel

private def roots3 : List Bits :=
  [(0,3,0,2,0,3),
   (3,0,0,2,3,0),
   (0,0,2,0,3,3),
   (3,3,2,0,0,0),
   (0,0,1,0,3,4),
   (0,3,0,1,0,4),
   (0,0,1,0,4,3),
   (3,0,0,1,4,0),
   (0,4,0,1,0,3),
   (4,0,0,1,3,0),
   (3,4,1,0,0,0),
   (4,3,1,0,0,0)]

private theorem fail3 : (roots3.any withHub) = false := by decide +kernel

private def roots4 : List Bits :=
  [(0,3,0,0,3,3),
   (3,3,0,0,0,3),
   (3,0,0,0,3,3),
   (3,3,0,0,3,0)]

private theorem fail4 : (roots4.any withHub) = false := by decide +kernel

theorem exhausted : (minima 4).any withHub = false := by
  rw [show minima 4 = roots0 ++ roots1 ++ roots2 ++ roots3 ++ roots4 by rfl]
  simp only [List.any_append,fail0,fail1,fail2,fail3,fail4,Bool.or_false]

theorem no_uniform {x : Grid} (h : Actual x)
    (k : rim x = seed 5 pairs8)
    (w : ∀ i, widthOf (project x i) = 67)
    (l : levels x = (0,3,8,14,11,5)) : False := by
  obtain ⟨m,a,r⟩ := fit_uniform h k w l
  have g := frontier_ok h k w
  obtain ⟨d,j,p⟩ := g 4
  rw [r] at h
  have e : (minima 4).any withHub = true :=
    List.any_eq_true.mpr ⟨d,j,walk_ok m a g (last8_ok h) _ p⟩
  rw [exhausted] at e
  contradiction

theorem no_eight {L : List (Box 5)} (h : Double L) (e : Exceptional L) (c : C L 2 = 8) :
    False := by
  obtain ⟨A,hA,eA,s,g,r⟩ := labelled h e
  have u := (r 2).trans c
  have m := match8 g u
  obtain ⟨v,w⟩ := uniform_if blank8 centre8 hA eA s m u
  have := size5 A
  have := vol5 hA
  have := eA.1
  have a := eA.2.1
  have b := eA.2.2.1
  have z : C A 5 = 5 := by omega
  refine no_uniform (actual hA eA) ?_ (fun i => (sizes hA eA i).trans (w i)) ?_
  · rw [seed_eq eA s,z,m]
  · rw [levels_eq,a,b,u,v,z,show C A 4 = 11 by omega]

theorem ten_floor {L : List (Box 5)} (h : Double L) (m : L.length = 41)
    (a : C L 0 = 0) (b : C L 1 = 3) : 10 ≤ C L 2 := by
  have := vol5 h
  have := (Yarrow.sparse h (by decide)).1 a b
  have := Zinc.rank_gap h a b
  have := (cone5 h).1
  apply Nat.le_of_not_gt
  intro v
  have d : C L 2 = 8 := by omega
  exact no_eight h ⟨m,a,b,.inl ⟨d,by omega⟩⟩ d

end Ternary.Cedar
