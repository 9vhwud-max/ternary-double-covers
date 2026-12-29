import Ternary.VelvetwingFlow

/-! An edge leaving the class exhibits its odd count already at a point. -/
namespace Ternary.Mountainjay
open Lower Chart
set_option maxHeartbeats 4390000
set_option maxRecDepth 4396

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
def dots : {n : Nat} → Point n → Window n
  | 0,_ => ()
  | _+1,(i,x) => (some i,dots x)

theorem at_point (b : Box d) (p : Point d) : oddHit (dots p) b=hit b p := by
  unfold oddHit
  induction d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,p⟩ := p
    have e : b.1.hit i=0 ∨ b.1.hit i=1 := by cases b.1 <;> simp [Side.hit] <;> grind
    rcases e with e|e <;> simp [dots,vol,hit,overlap,e,ih]

theorem unique (h : CometCore.Twice L) (u : b∈L) (v : c∈L)
    (e : key a=key b) (n : key b≠key c) (w : live b c) :
    ∃ x, CometInd.charge (memberOf a) L x%2=1 := by
  have t : b≠c := fun g => n (congrArg key g)
  obtain ⟨A,q⟩ := front u v t
  obtain ⟨p,j⟩ := w
  have r : total L (fun c => hit c p)≤2 := Sandgrouse.ceiling h p
  rw [total_perm q,total_cons,total_cons] at r
  have g : hit b p≠0 ∧ hit c p≠0 := by
    unfold inter at j
    exact ⟨fun z => j (by rw [z,Nat.zero_mul]),fun z => j (by rw [z,Nat.mul_zero])⟩
  have s : total A (fun d => memberOf a d*hit d p) ≤ total A (fun d => hit d p) := by
    apply total_le
    intro m _
    unfold memberOf
    split <;> simp
  have f : key a≠key c := fun z => n (e.symm.trans z)
  refine ⟨dots p,?_⟩
  rw [CometInd.charge,total_perm q,total_cons,total_cons]
  simp only [at_point]
  rw [memberOf,memberOf,ite_eq_left e,ite_eq_right f,Nat.one_mul,Nat.zero_mul,Nat.zero_add]
  omega

end Ternary.Mountainjay
