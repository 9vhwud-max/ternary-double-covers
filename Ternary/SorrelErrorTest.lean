import Ternary.SorrelErrorFaces

/-! An explicit common parameterization of the free directions. -/
namespace Ternary.SorrelError
open Cycle Lift
set_option maxHeartbeats 14770000
set_option maxRecDepth 14776

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
def put : {n : Nat} → Face n → (Nat → Letter) → Point n
  | 0,_,_ => ()
  | _+1,x,v => match x.1 with
    | some a => (a,put x.2 v)
    | none => (v 0,put x.2 (fun i => v (i+1)))

def omitAt : {n : Nat} → Face n → Box n → Nat → Letter
  | 0,_,_,_ => 0
  | _+1,x,b,i => match x.1 with
    | some _ => omitAt x.2 b.2 i
    | none => if i=0 then tag b.1 else omitAt x.2 b.2 (i-1)

theorem force (x : Face n) (b : Box n) (v : Nat → Letter)
    (p : fits x b=true) (h : Allows (List.range (count x)) v (omitAt x b)) :
    hit b (put x v)=1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [fits,Bool.and_eq_true] at p
    obtain ⟨l,r⟩ := p
    cases e : x.1 with
    | some a =>
      rw [e,good,decide_eq_true_eq] at l
      have g := ih x.2 b.2 v r (by
        intro i t
        have k := h i (by simpa [count,e] using t)
        simpa [omitAt,e] using k)
      simp [hit,put,e,l,g]
    | none =>
      rw [e] at l
      have k := h 0 (by simp [count,e])
      have a := localHit b.1 l (v 0) (by simpa [omitAt,e] using k)
      have g := ih x.2 b.2 (fun i => v (i+1)) r (by
        intro i t
        have d := h (i+1) (by simpa [List.mem_range,count,e] using t)
        simpa [omitAt,e] using d)
      simp [hit,put,e,a,g]

end Ternary.SorrelError
