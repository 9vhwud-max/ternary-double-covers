import Ternary.FulvettaAxes

/-! Expand every fixed singleton to a common pair, preserving the partial double. -/
namespace Ternary.Fulvetta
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
open Bowerbird FiberPair Tilia

theorem inflate (p : Panel A) (w : W) :
    (∀ b∈A, hitOn (axes d) (omitted b) w=0) ∨
    ∃ x : Point d, ∀ b∈A, hitOn (axes d) (omitted b) w=hit b x := by
  induction d with
  | zero => exact .inr ⟨(),fun _ _ => rfl⟩
  | succ d ih =>
    have h : Panel (Row A) := panel_sub p (fun _ m => m)
    rcases ih h with z|⟨x,g⟩
    · left;intro b m
      rw [omit_step,z b.2 (List.mem_map_of_mem m)];split <;> rfl
    rcases fork p with t|⟨v,t⟩
    · right;refine ⟨(w d,x),?_⟩
      intro b m
      rw [omit_step,g b.2 (List.mem_map_of_mem m),show hit b (w d,x)=b.1.hit (w d)*hit b.2 x from rfl]
      have := t _ m
      cases e : b.1 with
      | one _ => rw [e] at this;contradiction
      | omitOne v =>
        by_cases a : v=w d
        · simp [colour,Side.hit,a]
        simp [colour,Side.hit,a,Ne.symm a]
    by_cases a : v=w d
    · left;intro b m;rw [omit_step,t b m,a,colour,ite_eq_left rfl]
    right;refine ⟨(v,x),?_⟩
    intro b m
    rw [omit_step,g b.2 (List.mem_map_of_mem m),show hit b (v,x)=b.1.hit v*hit b.2 x from rfl,t b m]
    simp [colour,a,Side.hit]

theorem valid (p : Panel A) (t : Twice A) :
    Valid (axes d) (A.map omitted) := by
  intro w
  unfold freq total
  rw [List.map_map]
  rcases inflate p w with g|⟨x,g⟩
  · left
    exact (congrArg List.sum (List.map_congr_left g)).trans
      ((total_const A 0).trans (Nat.zero_mul _))
  have q : (A.map ((fun b => hitOn (axes d) b w) ∘ omitted)).sum=tally A x :=
    congrArg List.sum (List.map_congr_left g)
  rw [q];exact t _

end Ternary.Fulvetta
