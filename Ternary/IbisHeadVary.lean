import Ternary.IbisCarryField

/-! Adaptively assigning the head of each observation. -/
namespace Ternary.IbisHead
open Cycle Lift
set_option maxHeartbeats 10810000
set_option maxRecDepth 10816

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
def vary (s : Pt n → Fin 3) (x : Pt n) : Pt (n+1) := grow (s x) x

theorem back {s : Pt n → Fin 3} (q : ∀ x, s x≠a) (v : Null B F) :
    Null (B.map (vary s)) (IbisCarry.send a F) := by
  intro z h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  rw [vary,IbisCarry.other (q x)]
  exact v x m

theorem blank (a : Fin 3) (F : Set n) (C : List (Pt n)) :
    Null (C.map (grow a)) (IbisCarry.send a F) := by
  intro z h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact IbisCarry.same _ _ _

end Ternary.IbisHead
