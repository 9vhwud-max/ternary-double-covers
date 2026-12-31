import Ternary.TagProjectionSums

/-! Transfer all occurrences to six tables without changing their cost. -/
namespace Ternary.TagBlock
open Cycle Lift
set_option maxHeartbeats 7780000
set_option maxRecDepth 7786

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection

noncomputable def insertOne (b : Box d) (u : Six) : Tables d :=
  fun t x => if t=u then Sunjay.dotAt (Snowjay.form b) x else 0

theorem unit_cost (b : Box d) (u : Six) : bill (insertOne b u)=1 := by
  have p : (fun t => area (insertOne b u t))=fun t => if t=u then 1 else 0 := by
    funext t
    by_cases k : t=u
    · subst t
      rw [ite_eq_left rfl]
      have e : insertOne b u u=Sunjay.dotAt (Snowjay.form b) := by funext x; simp [insertOne]
      rw [e,Sunjay.beam]
    rw [ite_eq_right k]
    have z : insertOne b u t=fun _ => 0 := by
      funext x
      simp [insertOne,k]
    rw [z,Marshjay.const,Nat.mul_zero]
  rw [bill,p,one6]

theorem per_box (W : Atlas d) (b : Box d) (u : Six) (m : word b=W u) (x : Colors d) :
    sum6 (fun t => insertOne b u t (observe (W t) x))=hit b (Snowjay.input x) := by
  have e : (fun t => insertOne b u t (observe (W t) x)) =
      fun t => if t=u then hit b (Snowjay.input x) else 0 := by
    funext t
    by_cases v : t=u
    · subst t; simp [insertOne,←m,Snowjay.works]
    simp [insertOne,v]
  rw [e,one6]

theorem build (L : List (Box d)) (W : Atlas d) (p : Bronzejay.Uses L W) :
    ∃ g : Tables d, bill g=L.length ∧
      ∀ x, sum6 (fun t => g t (observe (W t) x))=tally L (Snowjay.input x) := by
  induction L with
  | nil =>
    refine ⟨fun _ _ => 0,?_,fun _ => rfl⟩
    simp [bill,sum6,Marshjay.const]
  | cons b L ih =>
    obtain ⟨u,m⟩ := p b (by simp)
    obtain ⟨g,a,e⟩ := ih (fun c k => p c (List.mem_cons_of_mem _ k))
    refine ⟨fun t x => insertOne b u t x + g t x,?_,?_⟩
    · simp only [bill,Marshjay.add,sum_add]
      change bill (insertOne b u)+bill g=_
      rw [unit_cost,a,List.length_cons,Nat.add_comm]
    intro x
    rw [sum_add (fun t => insertOne b u t (observe (W t) x)) (fun t => g t (observe (W t) x)),
        per_box W b u m,e]
    rfl

end Ternary.TagBlock
