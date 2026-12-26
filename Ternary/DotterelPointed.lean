import Ternary.DotterelTransfer

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! Propagate the global request count into the grid count. -/

section
section
variable {M D K W F E G Q t : Nat}

theorem combine_pairs
    (hk : W^2 ≤ M*(d*D)) (hd : M*D^r ≤ M^r*E) (he : E ≤ 4^r*F) :
    M*W^(2*r) ≤ (4*d*M^2)^r*F := by
  have a := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hk r)
  rw [Nat.mul_pow,Nat.mul_pow] at a
  rw [Nat.pow_mul]
  apply Nat.le_trans a
  exact calc
    _ = M^r*d^r*(M*D^r) := by ac_rfl
    _ ≤ M^r*d^r*(M^r*(4^r*F)) :=
      Nat.mul_le_mul_left _ (Nat.le_trans hd (Nat.mul_le_mul_left _ he))
    _ = _ := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two,Nat.mul_pow]
      ac_rfl

theorem combine_blocks (p : M*F^Q≤M^Q*E) (v : d^t*E≤(d^r)^Q*G) :
    M*d^t*F^Q ≤ M^Q*(d^r)^Q*G := by
  rw [Nat.mul_comm M,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ p)
  rw [←Nat.mul_assoc,Nat.mul_comm _ (M^Q),Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ v

theorem normalize (M d r Q : Nat) :
    ((4*d*M^2)^r)^Q * (d^r)^Q = (2*d*M)^(2*(r*Q)) := by
  rw [← Nat.mul_pow,← Nat.mul_pow,← Nat.pow_mul,Nat.pow_mul (2*d*M)]
  have e : 4*d*M^2*d=(2*d*M)^2 := by
    rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two d]
    change 4*d*M^2*d=4*(d*d)*M^2
    ac_rfl
  rw [e]

theorem combine_both (hm : 0<M)
    (l : M*W^(2*r) ≤ (4*d*M^2)^r * F)
    (u : M*d^t*F^Q ≤ M^Q*(d^r)^Q*G) :
    M*d^t*W^(2*(r*Q)) ≤ (2*d*M)^(2*(r*Q))*G := by
  have h := Nat.pow_le_pow_left l Q
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0<M^Q from Nat.pow_pos hm)
  exact calc
    _ = M*d^t * (M^Q*W^(2*(r*Q))) := by ac_rfl
    _ ≤ M*d^t * (((4*d*M^2)^r)^Q*F^Q) := Nat.mul_le_mul_left _ h
    _ = ((4*d*M^2)^r)^Q*(M*d^t*F^Q) := by ac_rfl
    _ ≤ ((4*d*M^2)^r)^Q * (M^Q*(d^r)^Q*G) := Nat.mul_le_mul_left _ u
    _ = _ := by rw [←normalize]; ac_rfl

theorem demand {L : List (Box d)} (h : Double L) (hd : 0<d)
    (hm : 0<mass L) (small : mass L<4^d) (hr : 0<r) (hq : 0<q) :
    mass L*d^(q*r)*(4^d)^(2*(r*q^r)) ≤
      (2*d*mass L)^(2*(r*q^r))*Brant.tally (arrays L r q) := by
  have a := requests_total h
  have edge : (4^d)^2 ≤ mass L*(d*Brant.tally (spreadAt L)) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : 4^d ≤ Brant.tally (degree L)) 2) (window_pairs h)
  have se := moment (sites d) (spreadAt L) (countAt L) (fun _ e => spread_support e) hr
  have sf := moment (sites d) (tickets L r) (countAt L) (fun _ e => ticket_support e)
    (show 0<q^r from Nat.pow_pos hq)
  exact combine_both hm (combine_pairs edge se (transported L hr))
    (combine_blocks sf (volume L r hd hq))
end
end

/-! Repeated axes and the cost of distinguishing one sampled position. -/

section
section
theorem hits (t : List (Fin d)) :
    total (dirs d) (fun i => test (i ∈ t)) ≤ t.length := by
  rw [dir_sum]
  induction t with
  | nil => simp [no,axes_const]
  | cons a t ih =>
    have b (i : Fin d) : test (i ∈ a::t)≤(if i=a then 1 else 0)+test (i∈t) := by
      by_cases e : i=a
      · rw [ite_eq_left e]; exact Nat.le_trans (bit _) (Nat.le_add_right _ _)
      · simp [e]
    have b' := sumI_mono b
    rw [sumI_add,sumI_delta] at b'
    rw [List.length_cons]; omega

noncomputable def repeatAt (t : List α) := test (¬t.Nodup)

theorem repeat_head (a : α) (t : List α) :
    repeatAt (a::t)≤test (a∈t)+repeatAt t := by
  by_cases h : a∈t
  · rw [yes h]
    exact Nat.le_trans (bit _) (Nat.le_add_right _ _)
  · simp [repeatAt,h]

theorem repeat_limit (n d : Nat) :
    d*total (sample n (dirs d)) repeatAt ≤ d^n*n^2 := by
  induction n with
  | zero => simp [sample_empty,repeatAt,no]
  | succ n ih =>
    let T := sample n (dirs d)
    have step (t : List (Fin d)) (ht : t ∈ T) :
        total (dirs d) (fun i => repeatAt (i::t)) ≤ n + d*repeatAt t := by
      have a := total_le (dirs d) _ _ (fun i _ => repeat_head i t)
      rw [total_plus,total_const,dir_size,Nat.mul_comm (repeatAt t)] at a
      have b := hits t
      rw [sample_len ht] at b
      exact Nat.le_trans a (Nat.add_le_add_right b _)
    have e := total_le T _ _ step
    have sz : T.length=d^n := by rw [show T=sample n (dirs d) from rfl,sample_card,dir_size]
    rw [total_plus,total_const,sz,total_scale] at e
    rw [sample_sum,transpose]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    have h : n+n^2 ≤ (n+1)^2 := by rw [Nat.pow_two,Nat.pow_two]; grind
    rw [Nat.pow_succ,Nat.mul_comm (d^n),Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.add_le_add_left ih _)
      (by rw [Nat.mul_comm n,←Nat.mul_add]; exact Nat.mul_le_mul_left _ h)
end

section
def Symmetric (f : List α → α → Nat) :=
  ∀ u v, (∀ i, i∈u ↔ i∈v) → ∀ a, f u a=f v a

theorem Symmetric.tail {f : List α → α → Nat} (h : Symmetric f) (a : α) :
    Symmetric (fun t => f (a::t)) :=
  fun u v e => h _ _ (fun i => by simp only [List.mem_cons,e])

theorem Symmetric.flip {f : List α → α → Nat} (h : Symmetric f)
    (a b : α) (t : List α) : f (a::b::t) b=f (b::a::t) b :=
  h _ _ (fun _ => by simp only [List.mem_cons]; exact or_left_comm) _

theorem symmetric_sum (X : List α) (n : Nat) (f : List α → α → Nat) (h : Symmetric f) :
    total (sample (n+1) X) (fun t => total t (f t)) =
    (n+1)*total (sample n X) (fun t => total X (fun i => f (i::t) i)) := by
  induction n generalizing f with
  | zero =>
    rw [sample_sum]
    simp [sample_empty]
  | succ n ih =>
    let T := sample n X
    let fee := total (sample (n+1) X) (fun t => total X (fun i => f (i::t) i))
    have tail (a : α) : total (sample (n+1) X) (fun t => total t (f (a::t))) =
        (n+1)*total T (fun t => total X (fun b => f (b::a::t) b)) := by
      rw [ih (fun t => f (a::t)) (h.tail a)]
      apply congrArg (fun a => (n+1)*a)
      apply equal_on
      intro t _
      exact equal_on X (fun b _ => h.flip a b t)
    rw [sample_sum]
    simp only [total_cons,total_plus,tail,total_scale]
    have hh : total X (fun a => total (sample (n+1) X) (fun t => f (a::t) a))=fee :=
      transpose X _ (fun a t => f (a::t) a)
    have ht : total X (fun a => total T (fun t => total X (fun b => f (b::a::t) b)))=fee :=
      (sample_sum n X (fun t => total X (fun i => f (i::t) i))).symm
    rw [hh,ht]
    change fee + (n+1)*fee = (n+1+1)*fee
    rw [Nat.succ_mul (n+1),Nat.add_comm]
end
end

end Ternary.Dotterel
