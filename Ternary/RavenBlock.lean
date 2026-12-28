import Ternary.RavenBalanced

/-! Repeated ordered side pairs forbid arcs in panels of order six. -/
namespace Ternary.Raven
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

theorem source_pair (p : Panel A) (m : a∈A) (h : broad A x y) :
    isPair (axis a x)=1 := by
  rcases p x with t|⟨w,t⟩
  · have k := t a m
    cases s : axis a x <;> simp [s,isPair,zed] at k ⊢
  obtain ⟨b,r,u,_⟩ := h 0 (.one 0)
  rw [t b r] at u;contradiction

theorem target_pair (p : Panel A) (m : a∈A) (h : broad A x y) :
    isPair (axis a y)=1 := by
  rcases p y with t|⟨w,t⟩
  · have k := t a m
    cases s : axis a y <;> simp [s,isPair,zed] at k ⊢
  obtain ⟨b,r,_,u⟩ := h 0 (.one w)
  exact False.elim (u (t b r))

theorem never_loop (A : List (Box d)) (x : Fin d) : ¬broad A x x := by
  intro h
  obtain ⟨b,_,u,t⟩ := h 0 (.omitOne 0)
  exact t u

/-- Two occurrences agreeing in both slots exclude the arc, even if
the occurrences are equal as boxes. -/
theorem six_block (p : Panel (a::A)) (n : (a::A).length=6) (m : b∈A)
    (s : axis a x=axis b x) (t : axis a y=axis b y) : ¬broad (a::A) x y := by
  intro h
  have r := source_pair p List.mem_cons_self h
  obtain ⟨v,k⟩ : ∃ v, axis a x=.omitOne v := by
    cases e : axis a x with
    | one _ => simp [e,isPair] at r
    | omitOne v => exact ⟨v,rfl⟩
  have g := balanced h n v
  obtain ⟨c,l,z,w⟩ := h v (axis a y)
  have u : c∈A := by
    rcases List.mem_cons.mp l with u|u
    · exact False.elim (w (congrArg (fun b => axis b y) u))
    exact u
  have diff : b≠c := by rintro rfl;exact w t.symm
  have e := Fruitcrow.twice_total (countSide x v) m u diff
  have y' := s.symm.trans k
  rw [total_cons] at g
  simp only [countSide,k,z,y',ite_true] at g e
  omega

end Ternary.Raven
