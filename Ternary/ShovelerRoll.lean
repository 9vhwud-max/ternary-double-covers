import Ternary.ShovelerGrow

/-! Cost-free removal of an already pure column from the scan. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
theorem fits_grow {r : Nat} (h : Fits r A) (g : Grow A B) : Fits r B := by
  induction r generalizing d with
  | zero =>
    intro b hb
    obtain ⟨a,ha,i,rfl⟩ := g b hb
    exact sn_pair (h a ha) i
  | succ r ih =>
    cases d with
    | zero =>
      constructor
      · intro y w _ v
        obtain ⟨i,q⟩ := (by decide : ∀ v : Fin 3, ∃ i, v≠i) v
        exact ⟨i,q,fun _ _ _ => trivial⟩
      cases r with
      | zero => exact fun _ _ => trivial
      | succ => trivial
    | succ d => exact ⟨joint_grow h.1 g,ih h.2 (grow_skip g)⟩

def roll (b : Box (d+2)) : Box (d+2) := sn (tail b) b.2.1
def rolled (B : List (Box (d+2))) := B.map roll

theorem grow_empty (z : branch none B=[]) : Grow (skip B) (rolled B) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,e⟩ := Tattler.pair_first z (swap c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  change c.2.1=.omitOne i at e
  refine ⟨tail c,List.mem_map.mpr ⟨c,hc,rfl⟩,i,?_⟩
  unfold roll
  rw [e]

end Ternary.Shoveler
