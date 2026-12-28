import Ternary.RosellaEdges

/-! Prices bound the number of visible cuts, with a gain at a second coordinate. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
/-- Costs are shifted, so even an empty face can have positive price. -/
structure Ledger (B : Pool I) (p : Path I → Nat) : Prop where
  perm : ∀ {X Y}, X.Perm Y → p X=p Y
  split : ∀ {X i}, Valid X → Free X i → Greylag.four (fun u => p ((i,u)::X)) = 2*p X
  active : ∀ {X}, Valid X → Live (At B X) → 2≤p X

variable {p : Path I → Nat}

theorem scan_le (e : Ledger B p) (h : Valid X) (a : Free X i) (u : Cut) :
    2*scan (At B X) i u ≤ p ((i,u)::X) := by
  unfold scan unit
  split
  · rename_i t
    rw [←branch_at] at t
    exact e.active (valid_more h a u) t
  simp

theorem four_mul (r : Nat) (t : Cut → Nat) : Greylag.four (fun u => r*t u)=r*Greylag.four t := by
  simp only [Greylag.four,Nat.mul_add]

theorem sees (e : Ledger B p) (h : Valid X) (a : Free X i) :
    span (At B X) i ≤ p X := by
  have t := four_mono (scan_le e h a)
  rw [four_mul,e.split h a] at t
  unfold span;omega

theorem choices (a : Cut) : a=none ∨ a=some 0 ∨ a=some 1 ∨ a=some 2 := by
  cases a with
  | none => exact .inl rfl
  | some v => revert v;decide

theorem extra (f g : Cut → Nat) (h : ∀ u, f u≤g u) {u} (v : f u<g u) :
    Greylag.four f < Greylag.four g := by
  have h0 := h none
  have h1 := h (some 0)
  have h2 := h (some 1)
  have h3 := h (some 2)
  unfold Greylag.four
  rcases (show u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 from choices u) with
    rfl|rfl|rfl|rfl <;> omega

theorem price_two (e : Ledger B p) (h : Valid X) (a : Free X i) (b : Free X j)
    (d : i≠j) (f : Varies (At B X) i) (g : Varies (At B X) j) : 4≤p X := by
  have hh := sees e h a
  by_cases m : span (At B X) i<4
  · obtain ⟨x,hx,y,hy,hne⟩ := g
    obtain ⟨u,h1,h2⟩ := common hx hy m
    have hv : Varies (At B ((i,u)::X)) j := by
      rw [branch_at];exact ⟨x,⟨hx,h1⟩,y,⟨hy,h2⟩,hne⟩
    have hu := Nat.le_trans (spread hv) (sees e (valid_more h a u) (free_more b d.symm u))
    have hl : scan (At B X) i u≤1 := le_one _
    have hn := extra _ _ (scan_le e h a) (u:=u) (by omega)
    rw [four_mul,e.split h a] at hn
    have hs := spread f
    unfold span at hs;omega
  omega

end Ternary.Rosella
