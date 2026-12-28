import Ternary.BowerbirdReach

/-! When at most two axes are missed, a box can hit all the prescribed letters. -/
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

/-- At most two coordinates outside the trigger and the fan. -/
def Near (C : List (Box d)) (i : Fin d) :=
  Fan C i ∧ ∃ j k : Fin d, ∀ t : Fin d, t=i ∨ broad C i t ∨ t=j ∨ t=k

def Joint (A B : List (Box d)) (i : Fin d) :=
  ∀ j : Fin d, j=i ∨ broad A i j ∨ broad B i j

theorem fan_nonempty (n : Fan A x) : ∃ c, c∈A := by
  obtain ⟨_,_,_,q,_⟩ := n
  obtain ⟨c,m,_⟩ := q 0 (.one 0)
  exact ⟨c,m⟩

theorem one_letter (p : Panel A) (q : broad A x y) (a : Fin 3) :
    ∃ c∈A, (axis c y).hit a=1 := by
  obtain ⟨c,m,_,e⟩ := arc_visible p q 0 a
  exact ⟨c,m,e⟩

def Need (C : List (Box d)) (i j : Fin d) := j≠i ∧ ¬broad C i j

theorem two_letters (p : Panel A) (t : Twice A) (n : Fan A x)
    (m : Near B x) (y : Joint A B x) (f : Fin d → Fin 3) :
    ∃ c∈A, ∀ i, Need B x i → (axis c i).hit (f i)=1 := by
  obtain ⟨j,k,z⟩ := m.2
  have q (i : Fin d) (v : Need B x i) : broad A x i :=
    ((y i).resolve_left v.1).resolve_right v.2
  have l (i : Fin d) (v : Need B x i) : i=j ∨ i=k :=
    ((z i).resolve_left v.1).resolve_left v.2
  by_cases a : Need B x j
  · by_cases b : Need B x k ∧ j≠k
    · obtain ⟨c,h,r,s⟩ := triangle p t (q j a) (q k b.1) b.2 (f j) (f k)
      refine ⟨c,h,fun i v => ?_⟩
      rcases l i v with e|e <;> rw [e] <;> assumption
    obtain ⟨c,h,r⟩ := one_letter p (q j a) (f j)
    refine ⟨c,h,fun i v => ?_⟩
    have k' : i=j := by
      rcases l i v with e|rfl
      · exact e
      exact Classical.byContradiction (fun e => b ⟨v,Ne.symm e⟩)
    rwa [k']
  by_cases b : Need B x k
  · obtain ⟨c,h,r⟩ := one_letter p (q k b) (f k)
    refine ⟨c,h,fun i v => ?_⟩
    have t : i=k := (l i v).resolve_left (fun e => a (e ▸ v))
    rwa [t]
  obtain ⟨c,h⟩ := fan_nonempty n
  refine ⟨c,h,fun i v => ?_⟩
  rcases l i v with rfl|rfl <;> contradiction

end Ternary.Bowerbird
