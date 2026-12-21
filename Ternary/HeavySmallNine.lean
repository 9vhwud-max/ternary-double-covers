import Ternary.HeavySmallGlobal

namespace Ternary.Active.Refine.Foot.Offset.Free.Repay
open Lower Chart SupportCode Carrier Dual Cross
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {b c : Box d}
  {Catalog : List (Pair d)}


open Joint

variable {R : List (Box 9)} {D : List (Pair 9)}

theorem lift (cov : Double R) :
    2754 ≤ 171*C R 0 + 150*C R 1 + 84*C R 2 + 24*C R 3 := by
  have a (i : Fin 9) :
      306 ≤ 19*sum3 (fun v => C (restrictList R i v) 0) +
        14*sum3 (fun v => C (restrictList R i v) 1) +
        4*sum3 (fun v => C (restrictList R i v) 2) := by
    have := eight_cut (restrict_double cov i 0)
    have := eight_cut (restrict_double cov i 1)
    have := eight_cut (restrict_double cov i 2)
    simp only [sum3]; omega
  have t := sumI_mono a
  simp only [sumI_add,sumI_mul,all_axes,Nat.reduceAdd] at t
  rw [show sumI (fun _ : Fin 9 => 306) = 2754 by decide +kernel] at t
  omega

theorem layers (R : List (Box 9)) :
    138*C R 0 + 128*C R 1 + 76*C R 2 + 24*C R 3 ≤ Boost.gain R + 2112 := by
  have calcRow (k : Nat) (h : k ≤ 9) : Rise.raw 9 k =
      138*(if k=0 then 1 else 0)+128*(if k=1 then 1 else 0)+
      76*(if k=2 then 1 else 0)+24*(if k=3 then 1 else 0) := by
    unfold Rise.raw
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ 4≤k by omega) with rfl|rfl|rfl|rfl|k4
    · rw [Rise.inside (n:=9-0) (t:=0) (F:=Rise.tariff (Rise.area 9) 0) (a:=3) (b:=3) (c:=3) ?_]
      · decide
      intro t ht; unfold Rise.tariff Rise.area; repeat' first | omega | split
    · rw [Rise.inside (n:=9-1) (t:=0) (F:=Rise.tariff (Rise.area 9) 1) (a:=4) (b:=4) (c:=1) ?_]
      · decide
      intro t ht; unfold Rise.tariff Rise.area; repeat' first | omega | split
    · rw [Rise.inside (n:=9-2) (t:=0) (F:=Rise.tariff (Rise.area 9) 2) (a:=5) (b:=2) (c:=0) ?_]
      · decide
      intro t ht; unfold Rise.tariff Rise.area; repeat' first | omega | split
    · rw [Rise.inside (n:=9-3) (t:=0) (F:=Rise.tariff (Rise.area 9) 3) (a:=3) (b:=0) (c:=0) ?_]
      · decide
      intro t ht; unfold Rise.tariff Rise.area; repeat' first | omega | split
    · have q : Rise.Pattern (Rise.tariff (Rise.area 9) k) (0+(9-k)) 0 0 0 := by
        intro t ht; simp [Rise.tariff,show ¬k≤3 by omega]
      rw [Rise.inside q]
      simp [show k≠0 by omega,show k≠1 by omega,show k≠2 by omega,show k≠3 by omega]
  have e (b : Box 9) := calcRow (pairs b) (pairs_le b)
  have v := Rise.lower_raw R
  simp only [e,total_plus,total_scale] at v
  exact v

private theorem narrow {a b c k : Nat} (t : 3*a+2*b+c = 18) (e : c≤1)
    (h : a+2*b+4*c+8*k=39366) :
    (a=2 ∧ b=6 ∧ c=0) ∨ (a=6 ∧ b=0 ∧ c=0) := by
  have j : a=0 ∨ a=2 ∨ a=4 ∨ a=6 := by omega
  rcases j with j|j|j|j <;> omega

private theorem arithmetic {s y z g B w a b c k r f : Nat}
    (vol : a+2*b+4*c+8*k=39366)
    (bound : 96*512*(512-s) + 4*(4*(512*f) + max (2*(512*c) + w) (4*g+B)) ≤ 512*(y+z))
    (fee : f=3*a+2*b+c) (pos : 18 ≤ f) (bad : s < 512) (few : y ≤ 199) (slots : z ≤ 1*y)
    (hi : 2754 ≤ 171*a + 150*b + 84*c + 24*r)
    (lo : 138*a + 128*b + 76*c + 24*r ≤ g+2112) :
    s=511 ∧ y=199 ∧ z=199 ∧ c=0 ∧ ((a=6 ∧ b=0 ∧ r=72) ∨
      (a=2 ∧ b=6 ∧ r=63)) ∧ B ≤ 16 ∧ w ≤ 1792 := by
  have m : f=18 ∧ c≤1 := by
    clear vol hi lo fee
    omega
  have n := narrow (fee.symm.trans m.1) m.2 vol
  have q : 444 ≤ g := by
    clear vol m fee bound
    rcases n with n|n <;> omega
  have j : g ≤ 448 ∧ B ≤ 16 ∧ w ≤ 1792 ∧ s=511 ∧ y=199 ∧ z=199 := by
    clear vol hi lo n fee m
    omega
  clear vol m fee bound
  refine ⟨j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2,by omega,?_,j.2.1,j.2.2.1⟩
  rcases n with n|n
  · right; omega
  left; omega

theorem rigidity (cov : Double R) (small : R.length < 512)
    (idx : Cross.Lists R D) (few : D.length ≤ 199) :
    R.length = 511 ∧ D.length = 199 ∧ total D (slot R) = 199 ∧
    C R 2 = 0 ∧ ((C R 0 = 6 ∧ C R 1 = 0 ∧ C R 3 = 72) ∨
      (C R 0 = 2 ∧ C R 1 = 6 ∧ C R 3 = 63)) ∧
    Spare.bank R ≤ 16 ∧ fund R ≤ 1792 := by
  have f : 18 ≤ total R rate := minimum cov (by decide)
  have q := required cov (by omega) idx
  have l : total D (slot R) ≤ total D (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at l
  unfold amount at q
  have e : total R rate = 3*C R 0 + 2*C R 1 + C R 2 := by
    unfold C rate
    rw [←total_scale,←total_scale,←total_plus,←total_plus]
    apply congrArg (total R); funext b; split <;> split <;> split <;> omega
  obtain ⟨k,h⟩ := volume_low cov
  rw [Nat.mul_left_comm (2^9) 96,←Nat.mul_assoc 96] at q
  exact arithmetic h q e f small few l (lift cov) (layers R)

end Ternary.Active.Refine.Foot.Offset.Free.Repay
