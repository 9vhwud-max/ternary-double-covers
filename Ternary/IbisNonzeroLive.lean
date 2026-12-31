import Ternary.IbisComplementCeiling

/-! Detect nonempty regions and nonempty complementary regions. -/
namespace Ternary.IbisNonzero
open Cycle Lift
set_option maxHeartbeats 10920000
set_option maxRecDepth 10926

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
def Live (X : Set n) := X≠IbisPrice.nil n

theorem live : Live X ↔ ∃ x, X x=true := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro r
    apply p
    funext x
    cases u : X x with
    | false => rfl
    | true => exact False.elim (r ⟨x,u⟩)
  rintro ⟨x,q⟩ e
  rw [e] at q
  contradiction

theorem slice (v : Live P) :
    Live (part P 0) ∨ Live (part P 1) ∨ Live (part P 2) := by
  obtain ⟨x,t⟩ := live.mp v
  have e : part P (x 0) (fun i => x i.succ)=true := by
    rw [part,TraceShell.parts]; exact t
  have q := live.mpr ⟨_,e⟩
  rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) (x 0) with b|b|b <;>
    rw [b] at q
  · exact Or.inl q
  · exact Or.inr (Or.inl q)
  exact Or.inr (Or.inr q)

theorem complement (h : X≠full n) : Live (comp X) := by
  intro t
  apply h
  rw [←IbisSlice.compComp X,t]
  rfl

theorem dead (e : ¬Live X) : X=IbisPrice.nil n := Classical.byContradiction e

end Ternary.IbisNonzero
