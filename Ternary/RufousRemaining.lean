import Ternary.RufousDegree

/-! A positive double star freezes the axis without an arrow. -/
namespace Ternary.Rufous
open Lower Chart
set_option maxHeartbeats 2760000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem Quad.first (q : Quad i j k l) (u v : Cut) : Valid [(j,v),(i,u)] :=
  valid_more (valid_one i u) (free_one q.ab.symm u) v

theorem Quad.next (q : Quad i j k l) (u v : Cut) : Free [(j,v),(i,u)] k :=
  free_more (free_one q.ac.symm u) q.bc.symm v

theorem Quad.last (q : Quad i j k l) (u v w : Cut) : Free [(k,w),(j,v),(i,u)] l :=
  free_more (q.dc.next u v) q.cd.symm w

theorem pair_positive (h : Dense B p) (q : Quad i j k l) :
    1≤p [(j,none),(i,none)] := by
  have m := q.first none none
  have n := valid_more m (q.next none none) none
  have t := valid_more n (q.last none none none) none
  have y := h.supply t (by simp) (inside h q)
  have := edge_price h.toLedger n (q.last none none none) none
  have := edge_price h.toLedger m (q.next none none) none
  omega

theorem fixed (h : Dense B p) (q : Quad i j k l)
    (a : Arrow B j i) (b : Arrow B k i) :
    ∃ s, ∀ x, Stars B i x → x l=s := by
  obtain ⟨x,hx,_⟩ := a 0
  refine ⟨x l,?_⟩
  intro y hy
  apply Classical.byContradiction;intro t
  have c : Varies (Stars B i) l := ⟨y,hy,x,hx,t⟩
  have z := saturated h.toLedger (valid_one i none) (free_one q.ab.symm none)
    (free_one q.ac.symm none) (free_one q.ad.symm none) q.bc q.bd q.cd a b c (h.cap i)
  have := pair_positive h q
  omega

end Ternary.Rufous
