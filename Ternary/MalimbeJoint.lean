import Ternary.MalimbeCommon

/-! A shared union is paid once and the exclusive edge cells separately. -/
namespace Ternary.Malimbe
open Lower Chart
set_option maxHeartbeats 4900000
set_option maxRecDepth 4906

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}

theorem cells_add (h : CometCore.Twice (C++A)) (q : Longclaw.Partition C N) :
    ∃ X : List (Box d), X.length≤Woodshrike.pairs A.length ∧
      ∀ p, 2*(tally N p+tally X p)=tally (C++A) p := by
  obtain ⟨X,e,v⟩ := edge_cells A
  refine ⟨X,by rw [e];exact edges_le_pairs A,fun p => ?_⟩
  have f := h p
  rw [split_tally] at f ⊢
  have := q p
  have y := v p
  rcases (show tally A p=0 ∨ tally A p=1 ∨ tally A p=2 by omega) with t|t|t <;>
    rw [t] at y <;> omega

theorem alongside (h : CometCore.Twice G)
    (i : j≠v) (u : j≠o) (e : v≠o) (q : Longclaw.Partition (common G j) N)
    (r : Pay (projected G (some j)) k) :
    Pay G (k+N.length+Woodshrike.pairs (extra G j v).length+Woodshrike.pairs (extra G j o).length) := by
  obtain ⟨V,g,f⟩ := r
  obtain ⟨X,a,m⟩ := cells_add (twice_move (letter_twice h v) (separate_section G i)) q
  obtain ⟨Y,b,n⟩ := cells_add (twice_move (letter_twice h o) (separate_section G u)) q
  refine ⟨Nightowl.lift (.one j) V++Nightowl.lift (.omitOne j) N++
    Nightowl.lift (.one v) X++Nightowl.lift (.one o) Y,?_,?_⟩
  · simp only [List.length_append,lift_length]
    omega
  rintro ⟨c,p⟩
  have t (P Q : List (Box (d+1))) : tally (P++Q) (c,p)=tally P (c,p)+tally Q (c,p) :=
    Ploverling.plus P Q (fun a => hit a (c,p))
  rw [t,t,t,pin_mass,pin_mass,pin_mass,pin_mass]
  have l := f p
  rw [letter] at l
  have z := (m p).trans (section_mass G i p).symm
  have w := (n p).trans (section_mass G u p).symm
  rcases (show c=j ∨ c=v ∨ c=o by omega) with y|y|y <;> subst c <;>
    simp [Side.hit,i,u,e,Ne.symm i,Ne.symm u,Ne.symm e] <;> assumption

/-- Pay uniformly, using the first completion only to cut the common part. -/
def price (k c x y : Nat) :=
  k+1+Woodshrike.pairs (c-1)+(c-1)*x+Woodshrike.pairs x+Woodshrike.pairs y

theorem joint (h : CometCore.Twice G)
    (i : j≠v) (u : j≠o) (e : v≠o) (p : 0<(common G j).length)
    (r : Pay (projected G (some j)) k) :
    Pay G (price k (common G j).length (extra G j v).length (extra G j o).length) := by
  obtain ⟨N,n,z⟩ := Woodshrike.first
    (twice_move (letter_twice h v) (separate_section G i)) p
  obtain ⟨V,l,f⟩ := alongside h i u e z r
  exact ⟨V,by unfold price;omega,f⟩

end Ternary.Malimbe
