import Ternary.IbisProperEstimates

/-! Free observations for the supported line-even fields. -/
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
noncomputable def dim (X : Set n) := 2^n-rank (comp X)

def Supported (X F : Set n) := Even F ∧ IbisRegion.Zero (comp X) F

theorem balance (X : Set n) : dim X+rank (comp X)=2^n :=
  Nat.sub_add_cancel (IbisPrice.cap _)

theorem convert (p : Basis (comp X) C) :
    Free Even (A++C) ↔ Free (Supported X) A := by
  induction A with
  | nil => exact ⟨fun _ => True.intro,fun _ => p.2.1⟩
  | cons x A ih =>
    rw [List.cons_append,Free,Free,ih]
    constructor
    · rintro ⟨⟨f,l,h,k⟩,v⟩
      have m := p.2.2 f l (fun y e => k y (List.mem_append.mpr (Or.inr e)))
      exact ⟨⟨f,⟨l,m⟩,h,fun y e => k y (List.mem_append.mpr (Or.inl e))⟩,v⟩
    rintro ⟨⟨f,⟨l,m⟩,h,k⟩,v⟩
    exact ⟨⟨f,l,h,TraceLone.append k (IbisRegion.test p.1 m)⟩,v⟩

end Ternary.IbisFour
