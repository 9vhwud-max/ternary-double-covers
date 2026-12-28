import Ternary.RosellaRows

/-! Three simultaneous variations force a zero star at price five. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem var_live (f : Varies B i) : Live B := by
  obtain ⟨x,hx,_⟩ := f;exact ⟨x,hx⟩

theorem price (e : Ledger B p) (h : Valid X) (b : Free X j) (c : Free X k) (d : j≠k) :
    2*unit (Live (At B X)) + unit (Varies (At B X) j) +
      unit (Varies (At B X) k) ≤ p X := by
  have t := le_one (Live (At B X))
  by_cases w : Varies (At B X) j
  · rw [yes w]
    by_cases y : Varies (At B X) k
    · rw [yes y]
      have := price_two e h b c d w y;omega
    rw [no y]
    have := Nat.le_trans (spread w) (sees e h b);omega
  rw [no w]
  by_cases y : Varies (At B X) k
  · rw [yes y]
    have := Nat.le_trans (spread y) (sees e h c);omega
  rw [no y]
  by_cases z : Live (At B X)
  · have := e.active h z;omega
  rw [no z];simp

noncomputable def bill (B : Pool I) (i j k : I) (u : Cut) :=
  2*scan B i u + flag B i j u + flag B i k u

theorem bill_bound (e : Ledger B p) (h : Valid X)
    (a : Free X i) (b : Free X j) (c : Free X k) (f : i≠j) (g : i≠k) (d : j≠k) (u : Cut) :
    bill (At B X) i j k u ≤ p ((i,u)::X) := by
  have z := price e (valid_more h a u) (free_more b f.symm u) (free_more c g.symm u) d
  rw [branch_at] at z
  exact z

theorem bill_sum (B : Pool I) (i j k : I) :
    Greylag.four (bill B i j k)=2*span B i + diffsum B i j + diffsum B i k := by
  unfold bill
  rw [four_add,four_add,four_mul];rfl

theorem saturated (e : Ledger B p) (h : Valid X)
    (a : Free X i) (b : Free X j) (c : Free X k) (f : i≠j) (g : i≠k) (d : j≠k)
    (s : Three (At B X) i) (t : Three (At B X) j) (v : Varies (At B X) k) (m : p X≤5) :
    ¬Pin (At B X) i ∧ p ((i,none)::X)=0 := by
  have bd := bill_bound e h a b c f g d
  have w := four_mono bd
  rw [bill_sum,tri_span s,e.split h a] at w
  have l := tri_diffs s t
  have z : ¬Pin (At B X) i := by
    intro r;rw [yes r] at w
    have := mixed_diffs s v;omega
  refine ⟨z,?_⟩
  have y := pure_diffs s z v
  have zero : bill (At B X) i j k none=0 := by
    have he := absent z
    unfold bill scan flag
    rw [no he,no (show ¬Varies (Branch (At B X) i none) j from fun q => he (var_live q)),
      no (show ¬Varies (Branch (At B X) i none) k from fun q => he (var_live q))]
  apply Classical.byContradiction;intro ht
  have hh := extra _ _ bd (u:=none) (by omega)
  rw [bill_sum,tri_span s,e.split h a] at hh
  omega

end Ternary.Rosella
