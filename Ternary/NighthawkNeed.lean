import Ternary.NighthawkAccount

/-! A five-position shortfall forces three simultaneous broad pairs. -/
namespace Ternary.Nighthawk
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
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

noncomputable def flag (C : List (Box d)) (i j : Fin d) : Nat :=
  if broad C i j then 1 else 0

noncomputable def number (V : List (List (Box d))) (i j : Fin d) :=
    total V (fun C => flag C i j)

theorem first_pulse {C : List (Box 5)} (h : Panel C) (p : Twice C) :
    pulse (cut (bit C) none)≤flag C 0 1 := by
  by_cases e : pulse (cut (bit C) none)=1
  · have t : fires (bit C) 1 := by rw [fires];exact ⟨none,by rw [fires];exact e⟩
    obtain ⟨i,j,k,f,g,_,a,_⟩ := locate h p t
    have l : i=0 := by omega
    have r : j=1 := by omega
    rw [l,r] at a
    rw [flag,ite_eq_left a,e];exact Nat.le_refl _
  unfold pulse at e ⊢;omega

theorem three_forced {V : List (List (Box 5))} {M : List (Box 5)}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C)
    (v : V.flatten.length+M.length<32+groups V) :
    3≤number V 0 1 := by
  have y : hits V (lower bit none)≤number V 0 1 :=
    total_le _ _ _ (fun C m => first_pulse (p C m) (all_twice h e m))
  have := five_axes h e p
  omega

end Ternary.Nighthawk
