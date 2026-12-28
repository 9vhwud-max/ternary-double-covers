import Ternary.RollerTrio

/-! Control the two child counts separately and expose a split between warm heads. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

/-- The loose bound is used only on a star following an actual cut. -/
def Room (j n w k : Nat) := ∀ C W : List (Sheet j),
  Simple C → Simple W → C.length+W.length≤n → W.length≤w → Limit C W k

theorem short_room (j) : Room j 3 2 0 := fun _ _ _ _ => short

theorem hot_room (j) : Room j 3 3 1 := by
  intro C W _ h m w
  by_cases a : W.length≤2
  · exact enlarge (short m a) (by decide)
  have b : C=[] := List.length_eq_zero_iff.mp (by omega)
  subst C
  exact hot_three _ _ h w

theorem step_room {n w : Nat} (ih : Room j n w k)
    (g : Simple E) (h : Simple R) (x : Fin 3)
    (a : count E x+count R x≤n) (b : count R x≤w) :
    Limit (cutSheets (some x) E) (cutSheets (some x) R) k :=
  ih _ _ (simple_down g _) (simple_down h _) a b

theorem star_room {n w : Nat} (ih : Room j n w k)
    (g : Simple E) (h : Simple R)
    (a : E.length+R.length≤n+openCount R)
    (b : R.length+openCount E≤w+openCount R) :
    Limit (cutSheets none E) (incoming none E R) k := by
  have := open_sum g
  have := star_length E h
  exact ih _ _ (simple_down g _) (simple_in g h) (by omega) (by omega)

theorem top (E : List (Sheet (j+1))) (v) : count E v≤E.length :=
  child_le _ _

def Split (R : List (Sheet (j+1))) := LiteralAt R ∧ 0<openCount R

theorem divide (g : Simple R) (q : ¬Alike R) :
    ∃ r : Motion (j+1), Permutes r ∧ Split (R.map r.tag) := by
  have ex : ∃ e∈R, ∃ f∈R, ¬Parallel e f := by
    apply Classical.byContradiction
    intro h
    exact q (fun e he f hf => Classical.byContradiction (fun z => h ⟨e,he,f,hf,z⟩))
  obtain ⟨e,he,f,hf,n⟩ := ex
  obtain ⟨r,p,t⟩ := place_free n
  have x : r.tag e ∈ R.map r.tag := List.mem_map.mpr ⟨_,he,rfl⟩
  have y : r.tag f ∈ R.map r.tag := List.mem_map.mpr ⟨_,hf,rfl⟩
  by_cases a : (r.tag e).1=none
  · exact ⟨r,p,⟨_,y,literal (mapped p g) y (fun v => t (by simp [a,v]))⟩,open_pos x a⟩
  have b : (r.tag f).1=none := Classical.byContradiction (fun z => t (by simp [a,z]))
  exact ⟨r,p,⟨_,x,literal (mapped p g) x a⟩,open_pos y b⟩

end Ternary.Roller
