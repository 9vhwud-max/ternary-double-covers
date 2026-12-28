import Ternary.FantailSeparate

/-! Every missing arrow forces a fixed singleton and the missing reverse. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem freeze (h : Dense B p) (q : Quad i j k l) (b : ¬Arrow B j i) :
    Arrow B k i ∧ Arrow B l i ∧ ∃ s, ∀ x, Stars B i x → x j=s := by
  have r := (degree h q).1.resolve_left b
  have t := (degree h q.dc).1.resolve_left b
  exact ⟨r,t,fixed h q.cb.dc r t⟩

theorem focus (h : Dense B p) (q : Quad i j k l)
    (r : Arrow B k i) (t : Arrow B l i) {s : Side} (f : ∀ x, Stars B i x → x j=s)
    {u : Cut} (a : shows u s=1) : 4≤p [(j,u),(i,none)] := by
  have w : At B [(j,u),(i,none)]=Stars B i := by
    rw [branch_at]
    funext x;apply propext
    exact ⟨fun z => z.1,fun hx => ⟨hx,by rw [f x hx];exact a⟩⟩
  apply price_two h.toLedger (q.first none u) (q.next none u) (q.dc.next none u) q.cd
  · rw [w];exact tri_var r
  rw [w];exact tri_var t

theorem pair_price (h : Dense B p) (q : Quad i j k l)
    (r : Arrow B k i) (t : Arrow B l i) {a : Fin 3}
    (f : ∀ x, Stars B i x → x j=.omitOne a) : p [(j,none),(i,none)]≤2 := by
  have e := h.split (valid_one i none) (free_one q.ab.symm none)
  have z (u : Cut) : 4*shows u (.omitOne a)≤p [(j,u),(i,none)] := by
    by_cases y : shows u (.omitOne a)=1
    · rw [y];exact focus h q r t f y
    have w : shows u (.omitOne a)=0 := by unfold shows at y ⊢;omega
    rw [w];simp
  have v := z (some 0)
  have w := z (some 1)
  have y := z (some 2)
  have s := edge_card (.omitOne a)
  have m : shows none (.omitOne a)=0 := (by decide : ∀ b, shows none (.omitOne b)=0) a
  have := h.cap i
  simp only [Greylag.four,m] at s e
  omega

theorem mates (h : Dense B p) (q : Quad i j k l) (b : ¬Arrow B j i) :
    ¬Arrow B i j ∧ ∃ a, ∀ x, Stars B i x → x j=.one a := by
  obtain ⟨r,t,s,f⟩ := freeze h q b
  cases s with
  | one a =>
    obtain ⟨x,hx,_⟩ := r 0
    exact ⟨fun y => together_pair h q (.inl y) ⟨x,hx,a,f x hx⟩,a,f⟩
  | omitOne a =>
    have y : ¬Pin (Stars B i) j := by
      rintro ⟨x,hx,u,w⟩;rw [f x hx] at w;contradiction
    have := force_three h q y r t b
    have := pair_price h q r t f
    omega

end Ternary.Fantail
