import Ternary.OrchidUnitMany

/-! A first list below two thirds forces a universal test. -/
namespace Ternary.OrchidWitness
open Cycle Lift
set_option maxHeartbeats 21700000
set_option maxRecDepth 21706

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
theorem forced (h : Block 2 C X Y) (u : Y.length=2^C.length)
    (v : 3*X.length<2*2^C.length) :
    ∃ p∈special C, (Y.filter p).length=2^C.length := by
  by_cases a : ∀ p∈special C, ∃ x∈Y, p x=false
  · have l := OleariaRate.two (Nat.pow_pos (by decide)) (Nat.le_of_eq u) a
    have t := OleariaVolume.delay h l
    omega
  have b : ∃ p∈special C, ¬∃ x∈Y, p x=false := by
    exact Classical.byContradiction fun r =>
      a (fun p s => Classical.byContradiction fun t => r ⟨p,s,t⟩)
  obtain ⟨p,s,w⟩ := b
  have g : Y.filter p=Y := by
    apply List.filter_eq_self.mpr
    intro x m
    cases z : p x
    · exact False.elim (w ⟨x,m,z⟩)
    rfl
  exact ⟨p,s,by rw [g,u]⟩

end Ternary.OrchidWitness
