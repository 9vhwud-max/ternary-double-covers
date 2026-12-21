import Ternary.BeaconCutFinal

/-! A sharp witness requiring both the linked cut parities and the
power-of-two volume price. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


namespace Witness
open Side
set_option maxHeartbeats 4000000

def R : List (Box 2) :=
  [(one 0,one 0,()),(one 1,one 1,()),(one 2,omitOne 0,())]

def P : List (Box 2) :=
  [(omitOne 1,omitOne 1,()),(omitOne 2,omitOne 2,()),(omitOne 0,omitOne 0,()),(one 2,one 1,())]

def Q : List (Box 2) :=
  [(one 0,one 1,()),(omitOne 2,one 2,()),(omitOne 0,one 0,())]

def actual : List (Box 3) :=
  ((R ++ R).map fun b => (one 0,b)) ++ (P.map fun b => (omitOne 0,b)) ++
  (Q.map fun b => (omitOne 1,b)) ++ (Q.map fun b => (omitOne 2,b))

def view : Sketch 3 := .split 0 (R ++ R) (fun a => if a=0 then R ++ R else []) (fun _ => .stop)

theorem realized : Double actual ∧ Realizes view actual ∧ actual.length = 16 := by
  have e : ∀ i j k : Fin 3, tally actual (i,j,k,()) = 2 := by decide +kernel
  refine ⟨?_,?_,rfl⟩
  · intro p
    exact e p.1 p.2.1 p.2.2.1
  · rw [view,Realizes]
    refine ⟨rfl,?_,fun _ => trivial⟩
    intro a
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> rfl

theorem old : singles actual 0 + sum3 (floorCost actual 0) = 12 := by decide +kernel

def layout (A : List (Box 2)) :=
  let f := fun (u v : Cut) => profile A (u,v,()) % 2
  let row := fun u => [f u none,f u (some 0),f u (some 1),f u (some 2)]
  let single := fun u => tariff (d:=1) (fun y => profile A (u,y))
  let cross := fun a => tariff (d:=1) (fun y => profile A (none,y) + profile A (some a,y))
  ([row none,row (some 0),row (some 1),row (some 2)],
   [single none,single (some 0),single (some 1),single (some 2)],
   [cross 0,cross 1,cross 2])

theorem shape : layout P = layout Q ∧
    layout Q = ([[1,0,1,0],[0,0,1,1],[0,1,0,1],[1,1,0,0]],[1,1,1,1],[1,2,1]) := by
  decide +kernel

theorem prices :
    tariff (profile P) = 3 ∧ tariff (profile Q) = 3 ∧
    coins 2 (profile P (top 2)) = 4 ∧ coins 2 (profile Q (top 2)) = 2 := by decide +kernel

theorem separated :
    6 + (tariff (profile P) + 2*tariff (profile Q)) = 15 ∧
    6 + (coins 2 (profile P (top 2)) + 2*coins 2 (profile Q (top 2))) = 14 := by
  obtain ⟨x,y,z,t⟩ := prices
  rw [x,y,z,t];decide

theorem optimal : budget view = 16 := by
  rw [budget,←root realized.1]
  change charge (splitAt actual 0 (fun _ => .stop)) (profile actual) = 16
  simp only [splitAt,charge,descend_eq,sum3]
  change 6 + (chargeLeaf (profile P) + chargeLeaf (profile Q) + chargeLeaf (profile Q)) = 16
  obtain ⟨x,y,z,t⟩ := prices
  rw [chargeLeaf,chargeLeaf,x,y,z,t];decide

theorem minimum {L : List (Box 3)} (h : Double L) (s : Realizes view L) :
    16 ≤ L.length := optimal ▸ budget_bound h _ s

end Witness
end Ternary.BeaconCut
