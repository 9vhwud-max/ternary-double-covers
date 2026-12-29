import Ternary.MountainwrenSwap

/-! Preserve simultaneous balance by closing under actual opposite changes. -/
namespace Ternary.Mountainwren
open Lower Chart
set_option maxHeartbeats 5230000
set_option maxRecDepth 5236

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin
open Pettybird

def Edge (L : List (Item d)) (i : Fin d) (v w : Fin 3) (c u : Tail i) :=
  (∃ p, hit c p = 1 ∧ hit u p = 1) ∧
  Opp (level L i v c) (level L i w c) (level L i v u) (level L i w u)

theorem edge_of_flip {c u : Tail i} {p : Point (left (cut i true))}
    (g : Opp (tone L i v c * (hit c p : Int)) (tone L i w c * (hit c p : Int))
      (tone L i v u * (hit u p : Int)) (tone L i w u * (hit u p : Int))) :
    Edge L i v w c u := by
  have hc : hit c p = 1 := by
    rcases Murre.hit_cases c p with e|e
    · simp [Opp,e] at g
    exact e
  have hu : hit u p = 1 := by
    rcases Murre.hit_cases u p with e|e
    · simp [Opp,e] at g
    exact e
  refine ⟨⟨p,hc,hu⟩,?_⟩
  simp only [hc,hu,Int.natCast_one,Int.mul_one,complement,Opp] at g
  unfold Opp
  omega

theorem trade (h : Covers L) (R : Tail i → Prop)
    (hn : ∀ c ∈ rows L i, ∀ u ∈ rows L i, R c → Edge L i v w c u → R u) :
    Selects L i (fun c => if R c then w else v) := by
  intro p
  let f := fun c => tone L i v c * (hit c p : Int)
  let g := fun c => tone L i w c * (hit c p : Int)
  have hf : zsum (rows L i) f = 2 := exact_tone h i v p
  have hg : zsum (rows L i) g = 2 := exact_tone h i w p
  have he := split_sum (rows L i) f g R (hf.trans hg.symm)
    (fun c hc u hu ht he hh => he (hn c hc u hu ht (edge_of_flip hh)))
  refine Eq.trans ?_ (he.trans hf)
  congr 1
  funext c
  by_cases hr : R c <;> simp [hr,f,g]

end Ternary.Mountainwren
