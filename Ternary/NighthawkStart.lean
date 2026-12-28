import Ternary.NighthawkDebt

/-! Start the clipped recursion directly from a mixed cover. -/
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

theorem actual (h : Mixed V.flatten M) (e : Solid V)
    (p : ∀ C∈V, Panel C) :
    Start V bit ∧ Covered V bit M := by
  have v (x : Point d) (C) (m : C∈V) :
      2*bit C (Nene.here x)=tally C x := by
    have t := all_twice h e m x
    rw [bit,Nene.trace_point]
    omega
  refine ⟨⟨fun C m => ⟨C,p C m,all_twice h e m,rfl⟩,?_⟩,?_⟩
  · intro x
    have y : 2*total V (fun C => bit C (Nene.here x))=tally V.flatten x := by
      rw [←total_scale]
      have l : total V (fun C => 2*bit C (Nene.here x))=total V (fun C => tally C x) :=
        congrArg List.sum (List.map_congr_left (v x))
      rw [l]
      clear v h e p l
      induction V with
      | nil => rfl
      | cons C V ih =>
        rw [total_cons,ih,List.flatten_cons]
        simp [tally]
    have := h x;omega
  intro w
  have q := mixed_charge h w
  rw [flatten_high e] at q
  omega

theorem refund (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    groups V+Railbird.base V bit≤V.flatten.length :=
  Railbird.refund e (fun _ m => all_twice h e m) (fun C m => .inl (p C m))

end Ternary.Nighthawk
