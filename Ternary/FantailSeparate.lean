import Ternary.FantailClean

/-! Three pairwise separated coordinates force a positive price. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem together_pair (h : Dense B p) (q : Quad i j k l)
    (f : Arrow B i j ∨ Arrow B j i) : ¬Pin (Stars B i) j := by
  rcases f with f|f
  · rintro ⟨x,hx,w⟩
    have t := on_star.mp hx
    exact clear_arrow h q.ba f ⟨x,on_star.mpr ⟨t.1,w⟩,t.2⟩
  exact clear_arrow h q f

theorem independent (h : Dense B p) (q : Quad i j k l)
    (f : ¬Pin (Stars B i) j) (g : Arrow B i k ∨ Arrow B k i)
    (t : Arrow B j k ∨ Arrow B k j) (a : (i,none)∈X) (b : (j,none)∈X)
    (c : (k,none)∈X) : ¬Spark B X := by
  intro z
  have r := only_first z a b c f (together_pair h q.cb g) q.bc
  exact excludes (together_pair h q.ba.cb t) b c r q.ab q.ac

theorem costly (h : Dense B p) (q : Quad i j k l)
    (f : ¬Pin (Stars B i) j) (g : Arrow B i k ∨ Arrow B k i)
    (t : Arrow B j k ∨ Arrow B k j) (u : Cut) :
    1≤p [(k,none),(l,u),(j,none),(i,none)] := by
  have v := valid_more (q.first none none) (q.dc.next none none) u
  exact h.supply (valid_more v (q.dc.last none none u) none) (by simp)
    (independent h q f g t (by simp) (by simp) (by simp))

theorem force_three (h : Dense B p) (q : Quad i j k l) (f : ¬Pin (Stars B i) j)
    (g : Arrow B k i) (t : Arrow B l i) (b : ¬Arrow B j i) :
    3≤p [(j,none),(i,none)] := by
  have jk := (h.fork q.ab.symm q.bc q.ac).resolve_left b
  have jl := (h.fork q.ab.symm q.bd q.ad).resolve_left b
  have z (u : Cut) : 1≤p [(l,u),(j,none),(i,none)] := by
    have y := costly h q f (.inr g) (.inl jk) u
    have a := edge_price h.toLedger (valid_more (q.first none none) (q.dc.next none none) u)
      (q.dc.last none none u) none
    omega
  have x (u : Cut) := costly h q.dc f (.inr t) (.inl jl) u
  have v := h.split (q.first none none) (q.dc.next none none)
  have w := h.split (valid_more (q.first none none) (q.dc.next none none) none)
    (q.dc.last none none none)
  have y (u : Cut) : 1≤p [(k,u),(l,none),(j,none),(i,none)] := by
    rw [h.perm (List.Perm.swap _ _ _)]
    exact x u
  have r := four_mono y
  rw [w] at r
  change 4≤_ at r
  have := z (some 0)
  have := z (some 1)
  have := z (some 2)
  simp only [Greylag.four] at v
  omega

end Ternary.Fantail
