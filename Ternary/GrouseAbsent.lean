import Ternary.GrouseShared

/-! A missing rank-five column forces a positive paired second layer. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- Avoid the two J pairs of two fixed planes at once. -/
theorem uncovered (h : Double L) (d : Violet.Full L s) :
    ∃ i, s≠i ∧ nGap L i 5=0 := by
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d 0)
  obtain ⟨a',b',c',l,r,g⟩ := frame_of_minimum h (d 1)
  obtain ⟨sa,sb,sc,_,_,ab,ac,at',aj,bc,bt,bj,ct,cj,_,_⟩ := f.sep
  obtain ⟨i,mem,x,y⟩ := nonjoint (l:=l) (r:=r) ab ac bc
  have e : s≠i ∧ i≠t ∧ i≠j := by
    rcases mem with rfl|rfl|rfl
    · exact ⟨sa,at',aj⟩
    · exact ⟨sb,bt,bj⟩
    exact ⟨sc,ct,cj⟩
  refine ⟨i,e.1,Chickadee.no_gap ?_⟩
  intro z p k
  rcases flag_alt z i with n|n
  · have w := other_four f k e.1 n
    rcases (split_hits z s (u:=0) (v:=1) (by decide)).2 w with m|m
    · exact False.elim ((located f p m (by omega) e.1 n).elim e.2.1 e.2.2)
    exact False.elim ((located g p m (by omega) e.1 n).elim x y)
  exact n

theorem narrow (h : Double L) (m : L.length=78) (d : Violet.Full L s) :
    7≤C L 6 ∧ 1≤nPair L s 2 ∧ 20≤nPair L s 3 ∧ nGap L s 2≤8 ∧
      Skylark.W L≤714+2*nPair L s 3 := by
  obtain ⟨i,_,v⟩ := uncovered h d
  have := axis_price h i
  obtain ⟨lo,y,hi⟩ := range_at h m d i
  have z : 761≤Skylark.W L+C L 6 := by omega
  have := four_limit h m d
  obtain ⟨a,b,c,l⟩ := rank_bill h m d
  omega

end Ternary.Grouse
