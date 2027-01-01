import Ternary.TwinstarLowerLocate

/-! Complementary counting of an arbitrary binary observation rank. -/
namespace Ternary.HemlockRate
open Cycle Lift
set_option maxHeartbeats 12780000
set_option maxRecDepth 12786

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
noncomputable def rate (V : Set n → Prop) (X : Set n) :=
  deg V (full n) - deg V (comp X)

theorem enlarge (v : Linear V) (a : Incl X Y) : deg V X ≤ deg V Y := by
  obtain ⟨A,h,_,e⟩ := TwinstarCode.exactSize V X
  rw [←e]
  exact TwinstarField.upper v (TwinstarField.enlarge (fun _ => TwinstarCode.mono a) h)

theorem whole (V : Set n → Prop) : onSet V (full n) = V := by
  funext F
  exact propext ⟨fun a => a.1,fun a => ⟨a,fun _ _ => rfl⟩⟩

theorem account (v : Linear V) (X : Set n) :
    rate V X + deg V (comp X) = deg V (full n) :=
  Nat.sub_add_cancel (enlarge v (fun _ _ => rfl))

theorem mono (v : Linear V) (a : Incl X Y) : rate V X ≤ rate V Y := by
  have c : Incl (comp Y) (comp X) := by
    intro x e
    cases t : X x with
    | false => simp [comp,t]
    | true => simp [comp,a x t] at e
  exact Nat.sub_le_sub_left (enlarge v c) _

end Ternary.HemlockRate
