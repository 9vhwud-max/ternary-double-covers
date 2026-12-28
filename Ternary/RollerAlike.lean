import Ternary.RollerFour

/-! Parallel heads with unequal letters drop a label on every letter branch. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def Alike (W : List (Sheet j)) := ∀ e∈W, ∀ f∈W, Parallel e f

theorem alike_map {r : Motion j} (p : Permutes r) (h : Alike W) :
    Alike (W.map r.tag) := by
  intro e he f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  exact p.same _ _ (h _ ha _ hb)

theorem alike_down (h : Alike R) : Alike (cutSheets none R) := by
  intro e he f hf
  obtain ⟨a,ha,_,rfl⟩ := cut_mem.mp he
  obtain ⟨b,hb,_,rfl⟩ := cut_mem.mp hf
  exact (h _ ha _ hb).2

def Conflict (R : List (Sheet (j+1))) :=
  (∀ e∈R, e.1≠none) ∧ ∃ e∈R, ∃ f∈R, e.1≠f.1

theorem conflict (h : Alike R) (b : ∃ e∈R, ∃ f∈R, e≠f) :
    ∃ r : Motion (j+1), Permutes r ∧ Conflict (R.map r.tag) := by
  obtain ⟨e,he,f,hf,n⟩ := b
  obtain ⟨r,p,t⟩ := place n
  have a := alike_map p h
  have x : r.tag e ∈ R.map r.tag := List.mem_map.mpr ⟨_,he,rfl⟩
  have y : r.tag f ∈ R.map r.tag := List.mem_map.mpr ⟨_,hf,rfl⟩
  refine ⟨r,p,?_,_,x,_,y,t⟩
  intro z hz hu
  exact t (((a _ hz _ x).1.mp hu).trans ((a _ hz _ y).1.mp hu).symm)

theorem conflict_drop (h : Simple R) (p : Conflict R) (v : Fin 3) :
    count R v<R.length := by
  obtain ⟨e,he,f,hf,q⟩ := p.2
  exact separated_count h he hf q (p.1 _ he) (p.1 _ hf) v

theorem conflict_zero (p : Conflict R) : openCount R=0 := nothing_extra _ p.1

end Ternary.Roller
