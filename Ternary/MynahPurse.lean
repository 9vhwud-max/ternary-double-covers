import Ternary.MynahPrice

/-! Sharper input ceiling at size six, monotone over all sizes. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem receipts {V : List (Fin d)} (p : FlareCut.Balanced A) (s : singlesAt A j≤6)
    (m : Solo A j) (n : V.Nodup) (h : ∀ a∈V, Sends A a j) :
    total V (fun a => fee A a j) + (if V.length=4 then 1 else 0) ≤ 6 := by
  have bound := incoming_bound p m n h
  by_cases e : V.length=4
  · match V with
    | [] | [_] | [_,_] | [_,_,_] => simp at e
    | a::b::c::t::W =>
      have w : W=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at e;omega)
      subst W
      simp only [List.nodup_cons,List.mem_cons,not_or] at n
      have l := four_price p s (h a (by simp)) (h b (by simp)) (h c (by simp))
        (h t (by simp)) n.1.1 n.1.2.1 n.2.1.1 n.1.2.2.1 n.2.1.2.1 n.2.2.1.1
      rw [ite_eq_left e]
      change (fee A a j+(fee A b j+(fee A c j+(fee A t j+0))))+1≤6
      omega
  rw [ite_eq_right e]
  have b : total V (fun a => fee A a j)≤total V (fun _ => 2) := by
    apply total_le;intro a _;have := fee_bound A a j;omega
  rw [total_const] at b;omega

def purse (s : Nat) := if s=6 then 6 else (s-2)*(s/3)

theorem purse_eq (s : Nat) (g : s≤6) : purse s+scarce s=3+3*sixPay s := by
  have h := six_line s g
  by_cases x : s=6
  · subst s;decide
  simp [purse,sixPay,x] at *;omega

theorem purse_mono {s t : Nat} (g : s≤t) : purse s≤purse t := by
  unfold purse
  by_cases e : t=6
  · subst t
    have := purse_eq s g
    unfold purse sixPay at this
    rw [ite_eq_left (show (6:Nat)=6 from rfl)]
    split at this <;> split <;> omega
  rw [ite_eq_right e]
  split
  · next h =>
    have := Nat.mul_le_mul (show 4≤t-2 by omega) (show 2≤t/3 by omega)
    omega
  exact Nat.mul_le_mul (by omega) (by omega)

end Ternary.Mynah
