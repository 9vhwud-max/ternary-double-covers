import Ternary.CurrawongBonus

/-! The all-pair credit is used at most once even in lists allowing repetitions. -/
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

theorem dichotomy (C : List (Box d)) : bonus C=0 ∨ bonus C=140 := by
  unfold bonus;split <;> omega

theorem positive (u : bonus A=140) : ∃ b, b∈A := by
  by_cases h : A=[]
  · rw [bonus,ite_eq_right (fun e => e.1 h)] at u;contradiction
  exact List.exists_mem_of_ne_nil _ h

theorem unique (h : Regular V) (m : A∈V) (n : B∈V)
    (r : bonus A=140) (t : bonus B=140) : A=B := by
  apply Classical.byContradiction;intro q
  obtain ⟨a,x⟩ := positive r
  obtain ⟨b,y⟩ := positive t
  obtain ⟨z,u,v⟩ := meet_bonus (h.panel _ m) (h.panel _ n) x y r t
  have w := Fruitcrow.twice_total (fun C => bit C (Nene.here z)) m n q
  rw [lit x (h.panel _ m) (twice h m) u,lit y (h.panel _ n) (twice h n) v] at w
  have := (actual h.physical h.solid h.panel).1.2 z
  omega

theorem total_bonus (h : Regular V) : total V bonus≤140 := by
  by_cases u : ∃ A∈V, bonus A=140
  · obtain ⟨C,m,q⟩ := u
    obtain ⟨a,n⟩ := positive q
    have p := h.panel _ m
    obtain ⟨z,w,_⟩ := meet_bonus p p n n q q
    have t (B) (b : B∈V) : bonus B≤140*bit B (Nene.here z) := by
      by_cases g : bonus B=140
      · rw [g,←unique h m b q g,lit n p (twice h m) w];decide
      rw [(dichotomy B).resolve_right g];exact Nat.zero_le _
    have y := total_le _ _ _ t
    rw [total_scale] at y
    have := (actual h.physical h.solid h.panel).1.2 z
    omega
  have e : total V bonus=total V (fun _ => 0) := by
    apply congrArg List.sum;apply List.map_congr_left
    intro C m
    have y : bonus C≠140 := fun a => u ⟨C,m,a⟩
    exact (dichotomy C).resolve_right y
  rw [e,total_const,Nat.zero_mul]
  decide

end Ternary.Currawong
