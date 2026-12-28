import Ternary.BowerbirdWallet

/-! Replace all masks without changing the private budget. -/
namespace Ternary.Bowerbird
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
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

theorem packed (h : Mixed V.flatten M) (g : Solid V) (p : ∀ C∈V, Panel C) :
    Regular (pack V M) := by
  constructor
  · intro x
    have a : tally (pack V M).flatten x=tally V.flatten x+tally (clones M).flatten x := by
      simp [pack,tally]
    rw [a,clone_tally,h]
    rfl
  · intro C m
    rcases List.mem_append.mp m with k|k
    · exact g C k
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp k
    intro w;rw [total_cons,total_cons]
    change (vol w b+(vol w b+0))%2=0
    omega
  intro C m
  rcases List.mem_append.mp m with k|k
  · exact p C k
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp k
  intro i
  rcases Nene.atom_panel b i with y|⟨a,y⟩
  · left;intro c u
    have e : c=b := by simpa using u
    subst c;exact y _ List.mem_cons_self
  exact .inr ⟨a,fun c u => y c (by simpa using u)⟩

theorem ordered (h : Regular V) (R : Order d) : Regular (orderGroups R V) :=
  ⟨ordered_mixed R h.physical,ordered_solid R h.physical h.solid,ordered_panels R h.panel⟩

theorem same_wallet (V : List (List (Box d))) (R : Order d) :
    wallet (orderGroups R V)=wallet V := by
  have k := spent (orderGroups R V)
  obtain ⟨u,v⟩ := ordered_cost R V
  rw [u,v] at k
  have := spent V;omega

end Ternary.Bowerbird
