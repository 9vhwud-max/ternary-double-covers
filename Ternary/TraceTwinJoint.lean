import Ternary.TraceOracleRefund

/-! Simultaneous representatives for the contacts of two separate families. -/
namespace Ternary.TraceTwin
open Cycle Lift
set_option maxHeartbeats 10720000
set_option maxRecDepth 10726

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open TracePlane (row cost)
def Joint (w : ι → Pt n) (v : κ → Pt n) (Y : List (Pt n)) :=
  ∀ i j, i≠j → ∀ a b, a≠b → ∀ x, Hit (w i) x → Hit (w j) x →
    Hit (v a) x → Hit (v b) x →
    ∃ y∈Y, Hit (w i) y ∧ Hit (w j) y ∧ Hit (v a) y ∧ Hit (v b) y

theorem reverse (q : Joint w v Y) : Joint v w Y := by
  intro i j p a b s x t u r z
  obtain ⟨y,l,m,h,k,f⟩ := q a b s i j p x r z t u
  exact ⟨y,l,k,f,m,h⟩

theorem all (q : ∀ x, Twice w x → Twice v x → x∈Y) : Joint w v Y := by
  intro i j p a b s x t u r z
  exact ⟨x,q x ⟨i,j,p,t,u⟩ ⟨a,b,s,r,z⟩,t,u,r,z⟩

end Ternary.TraceTwin
