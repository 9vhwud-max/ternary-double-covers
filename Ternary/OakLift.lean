import Ternary.OakSix

/-! Weighted modular lifts through dimension nine. The tests use only integer arithmetic. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 9800000
set_option maxRecDepth 4096

theorem bounded {d a b w : Nat} (p : Nat → Nat)
    (prior : ∀ A : List (Box d), Modular A → a ≤ A.length)
    (priorCost : ∀ A : List (Box (d+1)), Modular A → b ≤ total A (fun x => p (pairs x)))
    (f : List Nat) (c e cap : Nat)
    (rate : ∀ k : Fin (d+2),
        Active.Modular.budget (d+1) (coeff f) k.val + c*(d+1+k.val) + e*p k.val ≤ cap)
    (ok : (w-1)*cap <
      allWeight (d+1) (fun t => 50400*coeff f t) 0 + c*(3*(d+1)*a) + e*b)
    {L : List (Box (d+1))} (h : Modular L) : w ≤ L.length := by
  have hs := Active.Modular.slice_price prior h
  have hc := total_le L
      (fun x => Active.Modular.budget (d+1) (coeff f) (pairs x) + c*(d+1+pairs x) + e*p (pairs x))
      (fun _ => cap) (fun x _ => rate ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_plus,total_scale,total_scale,total_const] at hc
  have hb := Nat.lt_of_lt_of_le ok
    (Nat.le_trans (Nat.add_le_add
      (Nat.add_le_add (Active.Modular.layer (coeff f) h) (Nat.mul_le_mul_left c hs))
      (Nat.mul_le_mul_left e (priorCost _ h))) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.mul_le_mul_right _ (by omega)

theorem lower7m {L : List (Box 7)} (h : Modular L) : 140 ≤ L.length :=
  bounded (a:=76) (b:=7382340) q7 (fun _ => six_mod) fee7
    [0,0,0,3,28,57,111,0] 16865280 488 236219904
    (by decide +kernel) (by decide +kernel) h

theorem lower8m {L : List (Box 8)} (h : Modular L) : 259 ≤ L.length :=
  bounded (a:=140) (b:=177176160) q8 (fun _ => lower7m) fee8
    [0,0,0,7,40,61,171,173,0] 56609280 117 905879520
    (by decide +kernel) (by decide +kernel) h

theorem lower9m {L : List (Box 9)} (h : Modular L) : 482 ≤ L.length :=
  bounded (a:=259) (b:=4783756320) q9 (fun _ => lower8m) fee9
    [0,0,0,39,167,274,377,1589,0,0] 557383680 72 10033551360
    (by decide +kernel) (by decide +kernel) h

end Ternary.Oak
