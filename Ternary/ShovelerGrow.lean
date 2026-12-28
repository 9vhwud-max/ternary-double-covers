import Ternary.ShovelerLast

/-! A last all-pair column cannot create a simultaneous obstruction. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
def Grow (A : List (Box (d+1))) (B : List (Box (d+2))) : Prop :=
  ∀ b∈B, ∃ a∈A, ∃ i : Fin 3, b=sn a (.omitOne i)

variable {C : List (Box (d+3))}

theorem prefix_seen {b : Box (d+2)} {i v : Fin 3} {u : Cut}
    (r : See (sn b (.omitOne v)) y (sn w u) i) : See b y w i := by
  refine ⟨r.1,?_⟩
  have f : (overlap y b.1 * vol (sn w u) (sn b.2.2 (.omitOne v))) % 2 ≠ 0 := r.2
  rw [sn_vol,←Nat.mul_assoc,Nat.mul_mod] at f
  intro g
  change (overlap y b.1*vol w b.2.2)%2=0 at g
  simp [g] at f

theorem joint_grow (h : Joint B) (g : Grow B C) : Joint C := by
  intro y x t v
  obtain ⟨w,u,rfl⟩ := finish (d:=d) x
  have r (i) : ∃ b∈B, See b y w i := by
    obtain ⟨c,hc,p⟩ := t i
    obtain ⟨b,hb,j,rfl⟩ := g c hc
    exact ⟨b,hb,prefix_seen p⟩
  obtain ⟨i,z,a⟩ := h y w r v
  refine ⟨i,z,?_⟩
  intro c hc f
  obtain ⟨b,hb,j,rfl⟩ := g c hc
  exact sn_pair (a b hb (prefix_seen f)) _

theorem grow_skip (g : Grow B C) : Grow (skip B) (skip C) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨a,ha,i,rfl⟩ := g c hc
  exact ⟨tail a,List.mem_map.mpr ⟨a,ha,rfl⟩,i,rfl⟩

end Ternary.Shoveler
