import Ternary.ChoughJoint

/-! At size 78 a repeated mark can meet other marks only in the J positions. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- No A-labelled crossing at a doubled direction of a 78-box cover. -/
theorem side (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (f : Frame L s u t j a b c) : ¬Ready L t := by
  intro r
  have y := lock h m n f r
  have v := partner h m n f r
  have e := outside h n f r v
  obtain ⟨p,q,k⟩ := double_caps h n
  have g (s : I) (d : Ready L s) := three_edges h y.point y.lines d
  have := g s ⟨u,f.minimum⟩
  have := g t r
  have := g j v
  have := halves L s 1
  have := halves L s 4
  have := y.lines
  have := y.edges
  have z := depth_short L s
  exact shortfall (depth_min h s).1 (N:=short L s) (by omega) y.own y.four q k (by omega)

/-- In any frame on a doubled direction, every other marked direction
is one of the two J coordinates. This uses actual minima, not a
classification supplied as a hypothesis. -/
theorem orientation (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (f : Frame L s u a b c i j) {t : I} (st : s≠t) (r : Ready L t) :
    t=i ∨ t=j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  rcases all t with p|p|p|p|p|p
  · exact False.elim (st p.symm)
  · exact False.elim (side h m n f (p ▸ r))
  · exact False.elim (side h m n f.ab (p ▸ r))
  · exact False.elim (hub h m n f (p ▸ r))
  · exact .inl p
  · exact .inr p

theorem reduced (h : Double L) (m : L.length=78) (n : 2≤many L s) :
    (∃ i j, i≠j ∧ s≠i ∧ s≠j ∧
      (∀ t, Ready L t → t=s ∨ t=i ∨ t=j) ∧
      (∀ u, Violet.Minimum L s u → ∃ a b c, Frame L s u a b c i j)) ∨
    (∀ t, Ready L t → t=s) := by
  classical
  by_cases y : ∃ t, Ready L t ∧ s≠t
  · obtain ⟨t,rt,st⟩ := y
    obtain ⟨v,w⟩ := (count_axis L s).2.2 (by omega)
    obtain ⟨a,b,c,i,j,f⟩ := frame_of_minimum h w
    have q : ∃ k, Slot L true s t k v := by
      rcases orientation h m n f st rt with e|e
      · exact ⟨j,e.symm ▸ (show Slot L true s i j v from ⟨a,b,c,f⟩)⟩
      exact ⟨i,e.symm ▸ (show Slot L true s j i v from ⟨a,b,c,f.ij⟩)⟩
    obtain ⟨k,p⟩ := q
    obtain ⟨a',b',c',g⟩ := p
    obtain ⟨_,_,_,_,sk,_,_,_,_,_,_,_,_,_,tk,_⟩ := g.sep
    refine .inl ⟨t,k,tk,st,sk,?_,?_⟩
    · intro x d
      by_cases r : s=x
      · exact .inl r.symm
      exact .inr (orientation h m n g r d)
    · obtain ⟨u,l⟩ := rt
      have z : Slot L true s t k v := ⟨a',b',c',g⟩
      exact fun w e => ((z.across h l).swap.across h e).swap
  exact .inr (fun t p => Classical.byContradiction (fun e => y ⟨t,p,Ne.symm e⟩))

end Ternary.Chough
