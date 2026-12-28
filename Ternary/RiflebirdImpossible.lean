import Ternary.RiflebirdCross

/-! Four coordinates with two targets per source cannot satisfy the star cap. -/
namespace Ternary.Riflebird
open Lower Chart
set_option maxHeartbeats 2780000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Fantail
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem obstruction (h : Dense B p) (q : Quad i j k l) (n : ¬Arrow B j i) : False := by
  obtain ⟨a,b,c,f,g,w⟩ := parts h q n
  have d := freeze h q n
  have e := h.split (valid_one i none) (free_one q.ab.symm none)
  have z := focus h q d.1 d.2.1 f ((Rosella.star _).mpr ⟨a,rfl⟩)
  have m := focus h q d.1 d.2.1 f (one_mark a)
  have x (v : Fin 3) : v≠a → 2≤p [(j,some v),(i,none)] :=
    fun r => off_letter h q f g w r
  have := h.cap i
  have := x 0;have := x 1;have := x 2
  simp only [Greylag.four] at e
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

theorem impossible (h : Dense B p) (q : Quad i j k l) : False := by
  have r : Arrow B j i := Classical.byContradiction (obstruction h q)
  have s : Arrow B k i := Classical.byContradiction (obstruction h q.cb)
  have t : Arrow B l i := Classical.byContradiction (obstruction h q.dc.cb)
  exact no_three h.toBoard r s t q.bc q.bd q.cd

theorem no_board (B : Pool (Fin 4)) (p : Path (Fin 4) → Nat) : ¬Dense B p :=
  fun h => impossible h (i:=0) (j:=1) (k:=2) (l:=3)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

end Ternary.Riflebird
