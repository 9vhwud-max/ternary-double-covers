import Ternary.RiflebirdTwins

/-! Two directions of the off-letter contact raise the price twice. -/
namespace Ternary.Riflebird
open Lower Chart
set_option maxHeartbeats 2780000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Fantail
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat} {a b c u' v' : Fin 3}

theorem cross_cost (h : Dense B p) (q : Quad i j k l)
    (f : ∀ x, Stars B i x → x j=.one a) (g : ∀ x, Stars B k x → x l=.one b)
    (r : u'≠a) (s : v'≠b) :
    1≤p [(l,some v'),(k,none),(j,some u'),(i,none)] :=
  h.supply (valid_more (valid_more (q.first _ _) (q.next _ _) _) (q.last _ _ _) _)
    (by simp) (no_contact q f g r s)

theorem one_star (h : Dense B p) (q : Quad i j k l)
    (f : ∀ x, Stars B i x → x j=.one a) (g : ∀ x, Stars B k x → x l=.one b)
    (r : u'≠a) :
    1≤p [(k,none),(j,some u'),(i,none)] := by
  obtain ⟨v,t⟩ := (by decide : ∀ b : Fin 3, ∃ v, v≠b) b
  have x := cross_cost h q f g r t
  have y := edge_price h.toLedger (valid_more (q.first none (some u')) (q.next _ _) none)
    (q.last _ _ _) (some v)
  omega

theorem next_letter (h : Dense B p) (q : Quad i j k l)
    (f : ∀ x, Stars B i x → x j=.one a) (w : ∀ x, Stars B l x → x k=.one c)
    (r : u'≠a) (t : v'≠c) :
    1≤p [(k,some v'),(j,some u'),(i,none)] := by
  have x := cross_cost h q.dc f w r t
  rw [h.perm (List.Perm.swap _ _ _)] at x
  have y := edge_price h.toLedger (valid_more (q.first none (some u')) (q.next _ _) (some v'))
    (q.last _ _ _) none
  omega

theorem off_letter (h : Dense B p) (q : Quad i j k l)
    (f : ∀ x, Stars B i x → x j=.one a) (g : ∀ x, Stars B k x → x l=.one b)
    (w : ∀ x, Stars B l x → x k=.one c) (r : u'≠a) :
    2≤p [(j,some u'),(i,none)] := by
  have z := one_star h q f g r
  have y := h.split (q.first none (some u')) (q.next _ _)
  have x (v : Fin 3) : v≠c → 1≤p [(k,some v),(j,some u'),(i,none)] :=
    fun t => next_letter h q f w r t
  have := x 0;have := x 1;have := x 2
  simp only [Greylag.four] at y
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> omega

end Ternary.Riflebird
