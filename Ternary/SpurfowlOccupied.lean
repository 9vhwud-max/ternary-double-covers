import Ternary.SpurfowlOrder

/-! Partition every seven-term solid partial double with all four cuts occupied. -/
namespace Ternary.Spurfowl
open Lower Chart
set_option maxHeartbeats 4910000
set_option maxRecDepth 4916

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
open Malimbe

theorem sorted_pay (h : CometCore.Twice G) (i : j≠v) (u : j≠o) (e : v≠o)
    (g : orders G (some j)≤4) (q : 0<(common G j).length)
    (r : price (orders G (some j)-1) (common G j).length
      (extra G j v).length (extra G j o).length≤7) : Pay G 7 := by
  have w := up_to_four (letter_twice h j) (by rw [projection_size];exact g)
  rw [projection_size] at w
  obtain ⟨N,p,m⟩ := joint h i u e q w
  exact ⟨N,by omega,m⟩

theorem charge_three {c a b : Nat} (u : 2≤c) (v : a≤b) (g : 3≤c+a)
    (w : c+a+(c+b)=8) : price 2 c a b≤7 := by
  have e : (c=2 ∧ a=1 ∧ b=3) ∨ (c=2 ∧ a=2 ∧ b=2) ∨
      (c=3 ∧ a=0 ∧ b=2) ∨ (c=3 ∧ a=1 ∧ b=1) ∨ (c=4 ∧ a=0 ∧ b=0) := by omega
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem charge_empty {c a b : Nat} (u : 1≤c) (t : c≤2) (v : a≤b) (g : 4≤c+a)
    (w : c+a+b=7) : price 0 c a b≤7 := by
  have e : (c=1 ∧ a=3 ∧ b=3) ∨ (c=2 ∧ a=2 ∧ b=3) := by omega
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem all_letters (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (i : j≠v) (u : j≠o) (e : v≠o) (m : orders G (some j)≤orders G (some v))
    (n : orders G (some v)≤orders G (some o)) (p : 0<orders G (some j))
    (k : 0<orders G none) : Pay G 7 := by
  have w := reorder i u e G
  have a := minimum h z (some j)
  have b := minimum h z none
  have t : orders G (some j)=3 := by omega
  by_cases s : orders G none=3
  · have l := star_seen h z t
    have x := common_size G j
    have y := section_size G i
    have g := section_size G u
    apply sorted_pay h i u e (by omega) (by omega)
    rw [t]
    exact charge_three (by omega) (by omega) (by omega) (by omega)
  have f (j' : Fin 3) : 3≤orders G (some j') ∧ orders G (some j')≤4 := by
    rcases (show j'=j ∨ j'=v ∨ j'=o by omega) with a|a|a <;> subst j' <;> omega
  obtain ⟨N,l,q⟩ := allocation h (f 0).2 (f 1).2 (f 2).2
  have := f 0
  have := f 1
  have := f 2
  have := twice_length G
  exact ⟨N,by omega,q⟩

end Ternary.Spurfowl
