import Ternary.FantailColumns

/-! A positive double star rules out singleton pairs along every arrow. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem paid_row (h : Ledger B p) (a : Valid X) (b : Free X i) (c : Free X j) (e : i≠j)
    (u : Cut) : row (At B X) i j u ≤ p ((i,u)::X) := by
  have t := sees h (valid_more a b u) (free_more c e.symm u)
  rw [branch_at] at t
  exact t

theorem paid_area (h : Ledger B p) (a : Valid X) (b : Free X i) (c : Free X j) (e : i≠j) :
    area (At B X) i j ≤ 2*p X := by
  have t := four_mono (paid_row h a b c e)
  rw [h.split a b] at t
  exact t

theorem empty_row (r : ¬Pin B i) (j : I) : row B i j none=0 := by
  have m (u : Cut) : scan (Branch B i none) j u=0 := by
    apply no
    rintro ⟨x,hx,_⟩
    exact absent r ⟨x,hx⟩
  simp [row,span,Greylag.four,m]

theorem zero_across (h : Ledger B p) (a : Valid X) (b : Free X i) (c : Free X j) (e : i≠j)
    (s : Three (At B X) i) (t : Three (At B X) j) (d : p X≤5) (g : Pin (At B X) i) :
    p ((j,none)::X)=0 := by
  have low := at_least_ten s g t
  have high := paid_area h a b c e
  have r : ¬Pin (At B X) j := by
    intro y;have := eleven s g t y;omega
  rw [transpose] at low
  apply Classical.byContradiction;intro m
  have z := empty_row r i
  have u := extra _ _ (paid_row h a c b e.symm) (u:=none) (by omega)
  rw [h.split a c] at u
  unfold area at low
  omega

theorem clean (h : Dense B p) (q : Quad i j k l) (r : Arrow B j i) (s : Arrow B k i) :
    ¬Pin (Stars B i) j := by
  intro y
  have z := zero_across h.toLedger (valid_one i none) (free_one q.ab.symm none)
    (free_one q.ac.symm none) q.bc r s (h.cap i) y
  have := pair_positive h q.cb
  omega

theorem clear_arrow (h : Dense B p) (q : Quad i j k l) (r : Arrow B j i) :
    ¬Pin (Stars B i) j := by
  rcases (degree h q.cb.dc).1 with v|v
  · exact clean h q r v
  exact clean h q.dc r v

end Ternary.Fantail
