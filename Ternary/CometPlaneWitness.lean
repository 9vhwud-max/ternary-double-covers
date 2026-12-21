import Ternary.CometPlaneFive
import Ternary.CometPlaneExact
namespace Ternary.CometPlane
open Active Chart Lower SupportCode AuroraDense BeaconCut
open scoped Classical
variable {n d k : Nat}
set_option maxHeartbeats 3000000


namespace Example
open Side

def U : List (Box 3) :=
 [(one 0,one 0,one 0,()), (one 0,one 0,omitOne 0,()),
  (one 0,omitOne 0,one 0,()), (one 0,omitOne 0,omitOne 0,()),
  (omitOne 0,one 0,one 0,()), (omitOne 0,one 0,omitOne 0,()),
  (omitOne 0,omitOne 0,one 0,()), (omitOne 0,omitOne 0,omitOne 0,())]

def C : List (Box 3) :=
 [(one 0,one 0,one 1,()), (omitOne 1,omitOne 1,one 2,()),
  (one 0,omitOne 0,omitOne 2,()), (one 1,omitOne 0,one 2,()),
  (omitOne 0,one 2,omitOne 2,()), (one 2,omitOne 2,one 0,())]

def actual : List (Box 4) :=
  (C.map fun b => (one 1,b)) ++ (C.map fun b => (one 2,b)) ++
  (P.map fun b => (omitOne 0,b)) ++ (U.map fun b => (omitOne 1,b)) ++
  (U.map fun b => (omitOne 2,b))

def view : Sketch 4 := .split 0 (C ++ C) (fun a => if a=0 then [] else C) (fun _ => .stop)

theorem realized : Double actual ∧ Realizes view actual ∧ actual.length = 33 := by
  have e : ∀ i j k l : Fin 3, tally actual (i,j,k,l,()) = 2 := by decide +kernel
  refine ⟨?_,?_,rfl⟩
  · intro p
    exact e p.1 p.2.1 p.2.2.1 p.2.2.2.1
  · rw [view,Realizes]
    refine ⟨rfl,?_,fun _ => trivial⟩
    intro a
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> rfl

theorem flat : weight (profile U) = 64 ∧ U.length = 8 := by decide +kernel

theorem base : chargeLeaf (profile U) = 8 := by
  have a := leaf_bound U
  have b := tariff_mass (profile U)
  change weight (profile U) ≤ _ at b
  rw [flat.1] at b
  rw [flat.2] at a
  unfold chargeLeaf at *;omega

def single : Cut → List (Box 2)
 | none => [(one 0, one 2, ()), (one 1, one 0, ())]
 | some i => if i=0 then [(one 0, one 0, ()), (one 1, one 2, ())]
   else if i=1 then [(one 0, one 2, ()), (omitOne 2, omitOne 2, ())]
   else [(one 0, one 1, ()), (one 1, omitOne 0, ())]

def double (i : Fin 3) : List (Box 2) :=
  if i=0 then [(omitOne 2, omitOne 1, ())]
  else if i=1 then [(one 0, one 0, ()), (omitOne 2, one 1, ())]
  else [(one 1, one 0, ()), (omitOne 2, omitOne 0, ())]

theorem planesOnly :
    (∀ i, tariff (d:=2) (fun y => profile P (i,y)) ≤ 2) ∧
    (∀ i, tariff (d:=2) (fun y => profile P (none,y)+profile P (some i,y)) ≤ 2) := by
  have e : ∀ i j k, profile P (symbol i,symbol j,symbol k,())%2 =
      count (single (symbol i)) (symbol j,symbol k,())%2 := by decide +kernel
  have f : ∀ i j k, (profile P (none,symbol j,symbol k,()) +
      profile P (some i,symbol j,symbol k,()))%2 =
      count (double i) (symbol j,symbol k,())%2 := by decide +kernel
  constructor
  · intro u
    obtain ⟨i,rfl⟩ := symbol_surj u
    refine Nat.le_trans (tariff_le (single (symbol i)) _ ?_)
      ((by decide : ∀ i, (single (symbol i)).length ≤ 2) i)
    rintro ⟨v,w,⟨⟩⟩
    obtain ⟨j,rfl⟩ := symbol_surj v
    obtain ⟨k,rfl⟩ := symbol_surj w
    exact e i j k
  intro i
  refine Nat.le_trans (tariff_le (double i) _ ?_)
    ((by decide : ∀ i, (double i).length ≤ 2) i)
  rintro ⟨v,w,⟨⟩⟩
  obtain ⟨j,rfl⟩ := symbol_surj v
  obtain ⟨k,rfl⟩ := symbol_surj w
  exact f i j k

theorem tariffP : tariff (profile P) = 4 ∧ coins 3 (profile P (top 3)) = 2 := by
  refine ⟨Nat.le_antisymm ?_ ?_,by decide +kernel⟩
  · rw [tariff]
    apply coupled_le _ _ (fun _ => 2) (fun i => if i=0 then 4 else 2)
    · exact planesOnly.1
    · intro i; have := planesOnly.2 i;split <;> omega
    · decide
    · decide
    · decide
  have a := tariff_mass (profile P)
  change weight (profile P) ≤ _ at a
  rw [show weight (profile P) = 26 by decide +kernel] at a;omega

theorem vEq : view = splitAt actual 0 (fun _ => .stop) := by
  have h := realized.2.1
  rw [view,Realizes] at h
  rw [view,splitAt,h.1,funext h.2.1]

theorem eqP : bin actual 0 (.omitOne 0) = P := by rfl
theorem eqU1 : bin actual 0 (.omitOne 1) = U := by rfl
theorem eqU2 : bin actual 0 (.omitOne 2) = U := by rfl
theorem eqS : (oddSlice actual 0 none).length = 12 := by rfl

theorem old : budget view = 32 := by
  rw [budget,←root realized.1,vEq,splitAt,charge,sum3,eqS]
  simp only [descend_eq,eqP,eqU1,eqU2,charge]
  rw [base,chargeLeaf,tariffP.1,tariffP.2];decide

theorem sharp : Pays view (fun y => mass y (fun _ => 2)) 33 := by
  rw [←root realized.1,vEq]
  let p : Fin 3 → Nat := fun i => if i=0 then 5 else 8
  have e : 33 = (oddSlice actual 0 none).length + sum3 p := by rw [eqS];rfl
  rw [e]
  refine Pays.split 0 (oddSlice actual 0 none) (fun i => bin actual 0 (.one i))
    (fun _ => .stop) (profile actual) p ?_
  intro i;rw [descend_eq]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [eqP];exact Pays.joint exact.1
  · rw [eqU1];change Pays .stop (profile U) 8;rw [←base];exact Pays.basic _
  rw [eqU2];change Pays .stop (profile U) 8;rw [←base];exact Pays.basic _

theorem minimum {L : List (Box 4)} (h : Double L) (s : Realizes view L) :
    33 ≤ L.length := cutPrice h s sharp

end Example
end Ternary.CometPlane
