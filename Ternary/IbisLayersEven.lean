import Ternary.IbisLayersOne

/-! The odd-star ceiling pays for the full layer. -/
namespace Ternary.IbisLayers
open Cycle Lift
set_option maxHeartbeats 10960000
set_option maxRecDepth 10966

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
theorem exceptional (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (v : rank P<2^(n+1)) (h : part P 0=full n ∨ part P 1=full n ∨ part P 2=full n) :
    2*E P≤2^(n+1)*rank P := by
  have z := IbisComplement.cap (trace P)
  have R := IbisPrice.whole n
  rw [IbisWide.even]
  rcases short v h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have t := high P (Or.inl ((congrArg rank a).trans R))
    have e := IbisLimit.total _ p; have f := q.2 b; have g := r.2 c
    omega
  · have t := high P (Or.inr (Or.inl ((congrArg rank a).trans R)))
    have e := IbisLimit.total _ q; have f := p.2 b; have g := r.2 c
    omega
  have t := high P (Or.inr (Or.inr ((congrArg rank a).trans R)))
  have e := IbisLimit.total _ r; have f := p.2 b; have g := q.2 c
  omega

end Ternary.IbisLayers
