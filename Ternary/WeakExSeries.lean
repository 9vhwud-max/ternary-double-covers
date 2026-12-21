import Ternary.WeakExWalk
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

open Lift

def series : (n : Nat) → List (Box (4*n))
  | 0 => [(),()]
  | n+1 => build 4 (series n)

theorem valid (n : Nat) : Double (series n) := by
  induction n with
  | zero => intro z;rfl
  | succ n ih => exact Lift.valid 4 ih

theorem four (n : Nat) : Four (series n) := by
  induction n with
  | zero => intro i;exact Fin.elim0 i
  | succ n ih => exact four_step (valid _) ih

theorem aligned (n : Nat) : Aligned (series n) := by
  induction n with
  | zero => intro _ i;exact Fin.elim0 i
  | succ n ih => exact aligned_step (valid _) ih

theorem length (n : Nat) : 7*(series n).length = 8*2^(4*n) + 6*9^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 7*(build 4 (series n)).length = 8*2^(4*n+4)+6*9^(n+1)
    rw [Lift.size,Nat.pow_add 2,Nat.pow_succ 9,show (masks 4).length=9 by rfl]
    omega

theorem density (n : Nat) :
    30*4^(4*n) ≤ 31*census 1 1 (weakSet (series n)) + 30*132^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change 30*4^(4*n+4) ≤ 31*census 1 1 (weakSet (build 4 (series n))) + 30*132^(n+1)
    have := growth (valid n) (aligned n)
    rw [Nat.pow_add 4,Nat.pow_succ 132]
    omega

theorem many (n : Nat) :
    ∃ L : List (Box (4*n)), Double L ∧ Four L ∧ Five L ∧
      7*L.length = 8*2^(4*n) + 6*9^n ∧
      30*4^(4*n) ≤ 31*census 1 1 (weakSet L) + 30*132^n :=
  ⟨series n,valid n,four n,fun i => Nat.le_trans (four n i) (by decide),
    length n,density n⟩

theorem dense :
    ∃ L : List (Box 64), Double L ∧ Four L ∧ Five L ∧
      2^64 < L.length ∧ 1000*L.length < 1143*2^64 ∧
      9677*4^64 < 10000*census 1 1 (weakSet L) := by
  obtain ⟨L,h,w,v,l,r⟩ := many 16
  refine ⟨L,h,w,v,?_,?_,?_⟩ <;> omega

end Ternary.Active.Refine.Foot.Offset.WeakEx
