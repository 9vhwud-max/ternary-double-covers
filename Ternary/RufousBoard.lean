import Ternary.RosellaBill

/-! The common three-colour witnesses needed for a loss. -/
namespace Ternary.Rufous
open Lower Chart
set_option maxHeartbeats 2760000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
/-- A loss on a starred coordinate requires all three colours, each
marking the same other coordinates. -/
def Emits (B : Pool I) (X : Path I) (i : I) :=
  ∀ a, ∃ b, B b ∧ b i=.omitOne a ∧
    ∀ e∈X, e.1≠i → shows e.2 (b e.1)=1

def Spark (B : Pool I) (X : Path I) := ∃ i, (i,none)∈X ∧ Emits B X i

abbrev Stars (B : Pool I) (i : I) := At B [(i,none)]
def Arrow (B : Pool I) (j i : I) := Three (Stars B i) j

/-- An upper bound on single stars and a common witness for every zero. -/
structure Board (B : Pool I) (p : Path I → Nat) : Prop extends Ledger B p where
  cap : ∀ i, p [(i,none)]≤5
  supply : ∀ {X}, Valid X → X≠[] → ¬Spark B X →
    1≤p X

variable {p : Path I → Nat} {Y : Path I}

theorem on_star {x : I → Side} :
    Stars B i x ↔ B x ∧ ∃ v, x i=.one v := by
  simp [Stars,At,Rosella.Test,Rosella.star]

theorem valid_one (i : I) (u : Cut) : Valid [(i,u)] := by simp [Valid]

theorem free_one {i j : I} (e : i≠j) (u : Cut) : Free [(j,u)] i := by simp [Free,e]

theorem emits_three (h : Emits B X i) (a : Free Y i) (s : ∀ e∈Y, e∈X) :
    Three (At B Y) i := by
  intro v
  obtain ⟨x,hx,t,f⟩ := h v
  refine ⟨x,⟨hx,?_⟩,t⟩
  intro e m
  exact f _ (s e m) (fun r => a (List.mem_map.mpr ⟨e,m,r⟩))

theorem emits_arrow (h : Emits B X i) (m : (j,none)∈X) (e : i≠j) : Arrow B i j :=
  emits_three h (free_one e none) (by simpa using m)

theorem arrow_ne (h : Arrow B j i) : j≠i := by
  rintro rfl
  obtain ⟨x,hx,t⟩ := h 0
  obtain ⟨_,v,hv⟩ := on_star.mp hx
  rw [t] at hv;contradiction

theorem excludes (h : ¬Pin (Stars B i) j) (m : (i,none)∈X) (n : (j,none)∈X)
    (f : Emits B X k) (a : k≠i) (b : k≠j) : False := by
  obtain ⟨x,hx,_,w⟩ := f 0
  have si := (Rosella.star _).mp (w _ m a.symm)
  have sj := (Rosella.star _).mp (w _ n b.symm)
  exact h ⟨x,on_star.mpr ⟨hx,si⟩,sj⟩

end Ternary.Rufous
