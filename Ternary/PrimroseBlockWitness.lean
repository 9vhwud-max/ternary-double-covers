import Ternary.PrimroseBlockCenter

/-! Detect a short parity check from any positive deficit. -/
namespace Ternary.PrimroseBlock
open Cycle Lift
set_option maxHeartbeats 23410000
set_option maxRecDepth 23416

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
theorem witness (h : Block 2 C X Y) (v : X.length+Y.length < 2*2^C.length) :
    ∃ p R, (p::R).Sublist (special C) ∧ Fair Y R ∧ (∀ x∈Y, p x=code R x) ∧
      bill Y (p::R)=2*2^C.length ∧
      2^(R.length+1)*(2*2^C.length-(X.length+Y.length)) ≤ 2^C.length := by
  obtain ⟨e,⟨S,g,w⟩⟩ := center h v
  have a := safe h.1 e (k:=0) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨T,t,_,b,c⟩ := PeonyRoot.shortest a g w (Nat.le_refl _)
  cases T with
  | nil =>
    rw [NerineBudget.zero] at c
    have l := a.pos
    omega
  | cons p R =>
    obtain ⟨f,j⟩ := PeonyRoot.pivot (shorten b t) c
    refine ⟨p,R,t,f,j,by rw [c,e],?_⟩
    have z := full h (k:=R.length+1) (fun _ Q s l => b.delay Q s
      (by rw [Nat.one_mul] at l; rwa [e]))
    rw [Nat.mul_sub]
    omega

end Ternary.PrimroseBlock
