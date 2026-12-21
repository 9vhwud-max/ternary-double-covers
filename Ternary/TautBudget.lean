import Ternary.HeavySmallSharp

namespace Ternary.Active.Refine.Foot.Offset.Free.Taut
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

open Joint Dual
variable {R : List (Box 9)} {D : List (Pair 9)} {p : Pair 9}

private theorem narrow {a b c k : Nat} (t : 3*a+2*b+c = 18) (e : c≤1)
    (h : a+2*b+4*c+8*k=39366) :
    (a=2 ∧ b=6 ∧ c=0) ∨ (a=6 ∧ b=0 ∧ c=0) := by
  have j : a=0 ∨ a=2 ∨ a=4 ∨ a=6 := by omega
  rcases j with j|j|j|j <;> omega

private theorem scalar {a b c e v G F : Nat}
    (vol : a + 2*b + 4*c + 8*v = 39366)
    (fee : F = 3*a+2*b+c) (pos : 18 ≤ F)
    (hi : 2754 ≤ 171*a + 150*b + 84*c + 24*e)
    (lo : 138*a + 128*b + 76*c + 24*e ≤ G+2112) :
    38640 ≤ 4*(512*F) + max (1024*c) (4*G) := by
  apply Nat.le_of_not_lt;intro bad
  have m : F=18 ∧ c≤1 := by clear vol fee hi lo;omega
  have n := narrow (fee.symm.trans m.1) m.2 vol
  have t : 444 ≤ G := by
    clear vol m fee bad
    rcases n with n|n <;> omega
  clear n vol hi lo;omega

theorem minimum9 (cov : Double R) : 38640 ≤ Repay.amount R := by
  obtain ⟨v,h⟩ := volume_low cov
  have e : total R rate = 3*C R 0 + 2*C R 1 + C R 2 := by
    unfold C rate
    rw [←total_scale,←total_scale,←total_plus,←total_plus]
    apply congrArg (total R); funext b; split <;> split <;> split <;> omega
  have g := scalar h e (minimum cov (by decide)) (Repay.lift cov) (Repay.layers R)
  have t : Cross.doubles R = C R 2 := rfl
  clear h e
  unfold Repay.amount;rw [t,show 2^9 = 512 by decide,←Nat.mul_assoc 2];omega

theorem slots (cov : Double R) (sm : R.length ≤ 512) (idx : Cross.Lists R D) :
    96*(512-R.length) + 302 ≤ D.length + total D (slot R) := by
  have a := Repay.required cov sm idx
  rw [Nat.mul_left_comm (2^9) 96,←Nat.mul_assoc 96] at a
  have := minimum9 cov;omega

noncomputable def gap (R : List (Box 9)) (p : Pair 9) := 32 - Free.volume R p
noncomputable def loss (R : List (Box 9)) (p : Pair 9) :=
  if Free.volume R p = 32 then 0 else 1

theorem combine (h : Double L) :
    24*4^d + Repay.amount L ≤ 24*(2^d*L.length) + Cross.bill L := by
  have := Repay.reserve h
  have := Spare.reserve h
  unfold Repay.amount; omega

private theorem span {s n g c a D u : Nat} (bad : s < 512) (few : n ≤ 199)
    (pay : 24*262144+a ≤ 24*(512*s)+D) (cost : 38640 ≤ a) (cap : D ≤ 8*u)
    (left : g+u=32*n) (thin : c≤g) :
    g ≤ 2 ∧ c ≤ 2 ∧ 50928 ≤ D ∧ D ≤ 50944 := by omega

private theorem base (R : List (Box 9)) (p : Pair 9) : Free.volume R p ≤ 32 := by
  have q := (Free.capacity R p).1
  change 16 * Free.volume R p ≤ 512 at q;omega

theorem slack (cov : Double R) (bad : R.length < 512)
    (idx : Cross.Lists R D) (few : D.length ≤ 199) :
    total D (gap R) ≤ 2 ∧ total D (loss R) ≤ 2 ∧
    50928 ≤ Cross.bill R ∧ Cross.bill R ≤ 50944 := by
  have e : total D (gap R) + total D (Free.volume R) = 32 * D.length := by
    rw [←total_plus,←total_const]
    apply congrArg (total D);funext p
    exact Nat.sub_add_cancel (base R p)
  have a : total D (loss R) ≤ total D (gap R) := by
    apply total_le;intro p _
    have b := base R p
    unfold loss gap;split <;> omega
  exact span bad few (combine cov) (minimum9 cov) (Cross.budget cov idx) e a

theorem each (cov : Double R) (bad : R.length < 512)
    (idx : Cross.Lists R D) (few : D.length ≤ 199) (m : p ∈ D) :
    30 ≤ Free.volume R p ∧ (dist p.1 p.2 = 4 ∨ dist p.1 p.2 = 5) := by
  obtain ⟨U,V,e⟩ := List.append_of_mem m
  have a := (slack cov bad idx few).1
  rw [e] at a
  simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at a
  have f : gap R p ≤ 2 := by omega
  have l : 30 ≤ Free.volume R p := by unfold gap at f;omega
  have t := Free.bound R p
  have u := (overlap_size p.1 p.2).1
  have q : ∀ n : Fin 10, 30 ≤ (n.val - 3)*2^(9-n.val) → n.val=4 ∨ n.val=5 := by decide
  exact ⟨l,q ⟨dist p.1 p.2,by omega⟩ (Nat.le_trans l t)⟩

end Ternary.Active.Refine.Foot.Offset.Free.Taut
