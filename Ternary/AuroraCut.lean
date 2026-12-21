import Ternary.AuroraRoom
import Ternary.AuroraTightFinal

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

open AuroraDense
variable {d n : Nat} {L : List (Box d)} {M : Fin d → Prop}

/-- The original cover need not satisfy Five: only residual components
matter. Count all axes still in potential five-axis components. -/
theorem cutPair (h : Double L) (f : Fit L M 5 false) (thin : room L M ≤ 14) :
    3^size M * (34395347*2^(d-size M)/37748736+1) ≤ total L (cost M) := by
  induction d with
  | zero =>
    have s : cost M = fun _ => 1 := by funext x;rfl
    rw [s,total_const,show size M = 0 by rfl]
    have t := fourteen h (fun i => Fin.elim0 i) (by decide)
    omega
  | succ n ih =>
    by_cases e : ∃ i, M i
    · obtain ⟨i,m⟩ := e
      have a (x) := ih (restrict_double h i x) (fit_step f m x)
        (Nat.le_trans (shrinking f m x) thin)
      rw [cost_split m,size_skip m,Nat.succ_sub_succ_eq_sub,Nat.pow_succ,Nat.mul_right_comm]
      have := a 0;have := a 1;have := a 2
      omega
    have q (i) : ¬ M i := fun p => e ⟨i,p⟩
    have z : M = fun _ => False := funext fun i => propext (iff_false_intro (q i))
    have w : Five L := by
      intro i
      have a : AuroraDense.left L M i = component L i := by funext j;simp [AuroraDense.left,q]
      rw [←a];exact f.cap i (q i)
    rw [z] at thin
    have := usedRoom L w
    have p := ratio h w (by omega)
    have v : cost M = fun _ => 1 := by funext x;simp [AuroraDense.cost,AuroraDense.exponent,q,sumI_zero]
    rw [v,total_const]
    have a : 34395347*2^(n+1)/37748736+1 ≤ L.length := by
      apply Nat.succ_le_of_lt
      rwa [Nat.div_lt_iff_lt_mul (by decide : 0<37748736),Nat.mul_comm _ 37748736]
    simpa [size,q,sumI_zero] using a

theorem cutGeneral (h : Double L) (f : Fit L M 5 false) :
    3^size M * (418*2^(d-size M)/459+1) ≤ total L (cost M) :=
  cost_lift (fun t => 418*2^t/459+1) (fun h c _ =>
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0<459)).mpr
      (by rw [Nat.mul_comm _ 459];exact AuroraT.ratio h c))) h f

theorem threshold {A : List (Box (n+1))} (h : Double A) (w : Five A) (i : Fin (n+1))
    (dense : 582*2^n ≤ 459*singles A i) : 2^(n+1) < A.length := by
  have b (a) := AuroraT.ratio (restrict_double h i a) (inherit_five w i a)
  have := lengths A i
  have := b 0;have := b 1;have := b 2
  rw [Nat.pow_succ];omega

end Ternary.Aurora
