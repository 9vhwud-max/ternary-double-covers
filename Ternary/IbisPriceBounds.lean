import Ternary.IbisRegionBasis

/-! Rank compared with actual lists and with nested regions. -/
namespace Ternary.IbisPrice
open Cycle Lift
set_option maxHeartbeats 10760000
set_option maxRecDepth 10766

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
theorem witness (X : Set n) : ∃ A, Basis X A ∧ A.length=rank X :=
  ⟨_,Classical.choose_spec (IbisRegion.existsBasis X),rfl⟩

theorem lower (t : Within X A) (f : Free Even A) : A.length≤rank X :=
  IbisRegion.compare t f (Classical.choose_spec (IbisRegion.existsBasis X)).2.2

theorem upper (s : Reads X A) : rank X≤A.length :=
  IbisRegion.compare (Classical.choose_spec (IbisRegion.existsBasis X)).1
    (Classical.choose_spec (IbisRegion.existsBasis X)).2.1 s

theorem cap (X : Set n) : rank X≤2^n := by
  obtain ⟨A,p,e⟩ := witness X
  rw [←e]
  exact TraceSpan.small p.2.1

theorem mono (t : ∀ x, X x=true → Y x=true) : rank X≤rank Y := by
  obtain ⟨A,p,e⟩ := witness X
  rw [←e]
  exact lower (fun x h => t x (p.1 x h)) p.2.1

end Ternary.IbisPrice
