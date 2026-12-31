import Ternary.IbisFourCodimension

/-! Realizing the exact supported dimension by an explicit list certificate. -/
namespace Ternary.IbisFour
open Cycle Lift
set_option maxHeartbeats 10980000
set_option maxRecDepth 10986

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
open IbisNonzero (Live)
open IbisLimit (Prices)
theorem basis (X : Set n) :
    ∃ A, Free (Supported X) A ∧ Total (Supported X) A ∧ A.length=dim X := by
  obtain ⟨C,p,h⟩ := IbisPrice.witness (comp X)
  obtain ⟨A,_,t⟩ := IbisAugment.extend p X
  have z : cup (comp X) X=full n := by
    funext x; simp [cup,comp,full]
  rw [z] at t
  have u := IbisRegion.size t
  rw [IbisPrice.whole,List.length_append] at u
  refine ⟨A,(convert p).mp t.2.1,?_,by unfold dim; omega⟩
  rintro f ⟨l,v⟩ g x
  exact t.2.2 f l (TraceLone.append g (IbisRegion.test p.1 v)) x rfl

theorem upper (f : Free (Supported X) A) : A.length≤dim X := by
  obtain ⟨C,p,h⟩ := IbisPrice.witness (comp X)
  have u := TraceSpan.small ((convert p).mpr f)
  rw [List.length_append] at u
  unfold dim
  omega

end Ternary.IbisFour
