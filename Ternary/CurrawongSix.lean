import Ternary.CurrawongCertificate

/-! One unit of surplus per nonempty panel or clique component through dimension six. -/
namespace Ternary.Currawong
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
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

theorem six_panels {H : List (List (Box 6))} {P : List (Box 6)}
    (h : Mixed H.flatten P) (g : Solid H) (p : ∀ C∈H, Panel C) :
    64+groups H≤H.flatten.length+P.length := by
  have := six (packed h g p)
  have := packed_price H P
  omega

theorem through_six (n : d≤6) (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    2^d+groups V≤V.flatten.length+M.length := by
  by_cases l : d=6
  · subst d;exact six_panels h e p
  exact Raven.through_five (by omega) h e p

theorem clique_components (n : d≤6) (h : Mixed A M)
    (s : ∀ C, Island A C → AllMeet C) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      2^d+V.length≤A.length+M.length := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have m : Mixed V.flatten M := by intro x;rw [←perm_hit p];exact h x
  have q (C) (v : C∈V) := Bluethroat.clique (s C (e C v)) (all_twice m g v)
  have u := through_six n m g q
  rw [←p.length_eq] at u
  have z : groups V=V.length := by
    unfold groups
    refine Eq.trans ?_ (Eq.trans (total_const V 1) (Nat.one_mul V.length))
    unfold total;apply congrArg List.sum
    apply List.map_congr_left
    exact fun C v => by simp [Greylag.live,(e C v).1]
  rw [z] at u
  exact ⟨V,p,g,e,u⟩

end Ternary.Currawong
