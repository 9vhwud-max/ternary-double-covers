import Ternary.BustardOrder

/-! Every broad edge fills all nine letter pairs. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

def Visible (A : List (Box d)) (i j : Fin d) :=
  ∀ a b : Fin 3, ∃ c∈A, (axis c i).hit a=1 ∧ (axis c j).hit b=1

theorem reflect {i j : Fin d} (h : Visible A i j) : Visible A j i := by
  intro a b;obtain ⟨c,m,x,y⟩ := h b a;exact ⟨c,m,y,x⟩

theorem order_visible (R : Order d) {i j : Fin d} :
    Visible (A.map (reorder R.read)) i j ↔ Visible A (R.read i) (R.read j) := by
  constructor
  · intro h a b
    obtain ⟨c,m,x,y⟩ := h a b
    obtain ⟨u,l,rfl⟩ := List.mem_map.mp m
    rw [read_at] at x y
    exact ⟨u,l,x,y⟩
  intro h a b
  obtain ⟨c,m,x,y⟩ := h a b
  exact ⟨_,List.mem_map_of_mem m,by rw [read_at];exact x,by rw [read_at];exact y⟩

theorem side_hits (s : Side) (v) (p : isPair s=1) :
    s.hit v=1 ↔ s≠.omitOne v := by
  cases s <;> rename_i x <;> revert x v <;> decide

theorem arc_visible {i j : Fin d} (p : Panel A) (h : broad A i j) : Visible A i j := by
  intro a b
  obtain ⟨v,z⟩ : ∃ v : Fin 3, v≠a := by
    by_cases x : a=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm x⟩
  obtain ⟨c,m,t,l⟩ := h v (.omitOne b)
  exact ⟨c,m,by simp [t,Side.hit,Ne.symm z],(side_hits _ _ (Raven.target_pair p m h)).mpr l⟩

end Ternary.Bustard
