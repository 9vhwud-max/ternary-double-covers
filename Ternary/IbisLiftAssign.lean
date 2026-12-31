import Ternary.IbisHeadFree

/-! Choose an available layer for each point of a union. -/
namespace Ternary.IbisLift
open Cycle Lift
set_option maxHeartbeats 10820000
set_option maxRecDepth 10826

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
def part (P : Set (n+1)) (a : Fin 3) : Set n := fun x => P (grow a x)

def choose (P : Set (n+1)) (b c : Fin 3) (x : Pt n) : Fin 3 :=
  if part P b x then b else c

theorem avoids (h : b≠a) (k : c≠a) (P : Set (n+1)) (x : Pt n) :
    choose P b c x≠a := by
  rw [choose];split <;> assumption

theorem valid (u : Within (cup (part P b) (part P c)) B) :
    Within P (B.map (IbisHead.vary (choose P b c))) := by
  intro z t
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp t
  have e := IbisOrder.test.mp (u x m)
  rw [IbisHead.vary,choose]
  split
  next h => exact h
  next h => exact e.resolve_left h

end Ternary.IbisLift
