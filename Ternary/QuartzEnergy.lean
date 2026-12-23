import Ternary.QuartzNetwork
import Ternary.NovaDistanceDuo

/-! A direct bound on the union of marks and half-trace bits.
The exponential cost uses only coordinates where both sides
are pairs and are different. No multiplicity cap is imposed. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

theorem localPrice (p : FlareCut.Balanced A) (r : Nat)
    (F : Box d → Nat) (G : Box d → Box d → Nat)
    (rate : ∀ b ∈ A, ∀ c ∈ A, 2*r*span b c ≤ F b+F c+G b c) (x : Window d) :
    2*r*pressure A x ≤ rent A F G x := by
  by_cases z : count A x=0
  · rw [silent p z,Nat.mul_zero];omega
  have pos : 0 < count A x-1 := by have := even p x;omega
  have t := comparison (atPoint A x) F G (fun b c => 2*r*span b c)
    (fun b u c v => rate b (Carrier.marked.mp u).1 c (Carrier.marked.mp v).1)
  rw [NovaDistance.duos_scale,point_size] at t
  have e := Nat.mul_le_mul_left (2*r) (flow p x)
  rw [Nat.mul_left_comm] at e
  unfold rent
  rw [←Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le pos,Nat.mul_comm,Nat.mul_sub]
  omega

theorem price (p : FlareCut.Balanced A) (r : Nat)
    (F : Box d → Nat) (G : Box d → Box d → Nat)
    (rate : ∀ b ∈ A, ∀ c ∈ A, 2*r*span b c ≤ F b+F c+G b c) :
    3*r*booked A ≤ 3*r*(2^d*A.length)+expense A F G := by
  have a := census_mono 1 1 (localPrice p r F G rate)
  rw [census_mul] at a
  have v := Nat.mul_le_mul_left r (massBound p)
  have := invoice A F G
  grind

theorem tangent (k l : Nat) : 2^(k+1)*l ≤ 2^(k+1)*k + 2^l := by
  rcases Nat.le_total l k with h|h
  · exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right ..)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have t : 2*m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ j => rw [Nat.pow_succ];omega
  rw [Nat.mul_add,Nat.pow_add 2 k m,Nat.pow_succ]
  exact Nat.add_le_add_left (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ t) _

def energy (A : List (Box d)) := duos A fun b c => jointSize b c * 2^span b c

theorem bookBound (p : FlareCut.Balanced A) (k : Nat) :
    3*2^(k+1)*booked A ≤
      (k+3)*2^(k+1)*(2^d*A.length) + 2*energy A := by
  have t := price p (2^(k+1)) (fun _ => 2^(k+1)*k) (fun b c => 2*2^span b c)
    (fun b _ c _ => by have := tangent k (span b c);rw [Nat.mul_assoc];omega)
  rw [expense,total_const] at t
  simp only [Nat.mul_left_comm (jointSize _ _) 2,NovaDistance.duos_scale] at t
  unfold energy
  grind

theorem distance (b c : Box d) : span b c ≤ dist b c := by
  apply sumI_mono
  intro i
  cases axis b i with
  | one v | omitOne v =>
    cases axis c i with
    | one w | omitOne w => revert v w;decide

theorem cap (b c : Box d) : jointSize b c * 2^span b c ≤ 2^d := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (distance b c))) (pairDiscount b c)

theorem square (A : List (Box d)) :
    2*energy A + 2^d*A.length ≤ 2^d*(A.length*A.length) := by
  have u := NovaDistance.duos_const A (2^d)
  have v : energy A ≤ duos A (fun _ _ => 2^d) :=
    NovaDistance.duos_le _ _ _ (fun b _ c _ => cap b c)
  omega

def rate (k n : Nat) := ((k+3)*2^(k+1)-1+n)*n

theorem bill (p : FlareCut.Balanced A) (k : Nat) :
    3*2^(k+1)*booked A ≤ 2^d*rate k A.length := by
  have e := bookBound p k
  have t := square A
  have a : 0 < (k+3)*2^(k+1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have b : rate k A.length+A.length = ((k+3)*2^(k+1)+A.length)*A.length := by
    rw [rate,←Nat.succ_mul,show ((k+3)*2^(k+1)-1+A.length).succ =
        (k+3)*2^(k+1)+A.length by omega]
  have := congrArg (fun u => 2^d*u) b
  grind

theorem bound (p : FlareCut.Balanced A) (k : Nat) :
    6*2^(k+1)*NovaCover.weight A ≤
      (k+3)*2^(k+1)*(2^d*A.length) + 2*energy A := by
  have a := census_mono 1 1 (dominates p)
  rw [census_mul] at a
  have := Nat.mul_le_mul_left (3*2^(k+1)) a
  unfold NovaCover.weight
  have v := bookBound p k
  unfold booked at v
  grind

theorem logarithmic (p : FlareCut.Balanced A) (k : Nat) :
    6*2^(k+1)*NovaCover.weight A ≤ 2^d*rate k A.length := by
  have a := census_mono 1 1 (dominates p)
  rw [census_mul] at a
  have := Nat.mul_le_mul_left (3*2^(k+1)) a
  unfold NovaCover.weight
  have v := bill p k
  unfold booked at v
  grind

theorem affine (p : FlareCut.Balanced A) :
    48*NovaCover.weight A ≤ 2^d*((39+A.length)*A.length) :=
  logarithmic p 2

end Ternary.Quartz
