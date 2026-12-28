import Ternary.GrouseIntersections

/-! Above the fourth common parent the three J pairs coincide. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem four_limit (h : Double L) (m : L.length=78) (d : Violet.Full L s) :
    nPair L s 4≤4 := by
  by_cases r : 5≤nPair L s 4
  · obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d 0)
    apply False.elim
    apply no_aligned (s:=s) (t:=t) (j:=j) h m
    intro v
    by_cases y : 0=v
    · rw [← y]
      exact ⟨a,b,c,f⟩
    obtain ⟨x,p,k,e,l,w⟩ := common_four h d r y
    obtain ⟨bt,bj⟩ := (rails f p l).2.2.1 (by omega)
    obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
    exact other_pair h (d v) p w (by omega) st sj tj bt bj
  omega

theorem nonjoint {l r : I} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ k, (k=a ∨ k=b ∨ k=c) ∧ k≠l ∧ k≠r := by
  by_cases x : a≠l ∧ a≠r
  · exact ⟨a,.inl rfl,x⟩
  by_cases y : b≠l ∧ b≠r
  · exact ⟨b,.inr (.inl rfl),y⟩
  exact ⟨c,.inr (.inr rfl),by grind⟩

theorem other_four (f : Frame L s u a b c t j) {x : Box 6}
    (k : pairs x=5) (e : s≠i) (n : bit x i=0) : bit x s=1 := by
  have := f.sep.mass x
  have := Kestrel.bits x s; have := Kestrel.bits x a; have := Kestrel.bits x b
  have := Kestrel.bits x c; have := Kestrel.bits x t; have := Kestrel.bits x j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  rcases q i with r|r|r|r|r|r
  · exact False.elim (e r.symm)
  all_goals rw [r] at n; omega

end Ternary.Grouse
