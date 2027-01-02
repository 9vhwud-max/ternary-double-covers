import Ternary.PrimroseActualSingle

/-! Otherwise force two matching tests below fifteen eighths. -/
namespace Ternary.PrimroseActual
open Cycle Lift
set_option maxHeartbeats 23440000
set_option maxRecDepth 23446

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
open PrimroseBlock
open PrimroseCover
open PrimroseGap
theorem pair (h : Double (U++V)) (e : Synced U V)
    (b : ∀ p∈readout d, ∃ x∈V, p x=false)
    (w : 8*(U++V).length < 15*2^d) :
    ∃ p q, [p,q].Sublist (readout d) ∧ bill V [q]=V.length ∧ ∀ x∈V, p x=q x := by
  obtain ⟨p,R,t,l,f,g⟩ := short h e (k:=3) (by omega)
  cases R with
  | nil =>
    obtain ⟨x,a,s⟩ := b p (List.singleton_sublist.mp t)
    have v : p x=true := g _ a
    rw [v] at s
    contradiction
  | cons q R =>
    rw [List.length_cons] at l
    have a : R=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst R
    exact ⟨p,q,t,f _ (.refl _),fun x j => (g x j).trans (NerineParity.one q x)⟩

end Ternary.PrimroseActual
