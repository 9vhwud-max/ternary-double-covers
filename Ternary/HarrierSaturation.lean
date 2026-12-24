import Ternary.HarrierTransfer

/-! Saturation of the old-cube account and the induced perfect matching. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis Wagtail
variable {x : Box d} {R : List (Box d)}


theorem old_saturated (R : List (Box d)) (hx : pairs x=0)
    (e : 6*C R 3 ≤ 5*sumT (extra (rise x R)))
    {a b c : Fin (d+1)} (D : Distinct a b c)
    (t : 0<count (R.map (atop (.one 0))) a b c) :
    Five (rise x R) a b c := by
  let B := R.map (atop (.one 0))
  let A := rise x R
  have r (i j k) : 5*extra A i j k ≤ size3 B i j k := by
    by_cases z : Five A i j k
    · have q := extra_cost A i j k
      unfold size3 at q ⊢
      rw [old_cubes hx z.1] at q
      exact q
    simp [extra,z]
  have u : C B 3 = C R 3 := by
    simp [C,B,total,Function.comp_def,atop_one]
    rfl
  let T (i j k) := size3 B i j k - 5*extra A i j k
  have z (i j k) : T i j k + 5*extra A i j k = size3 B i j k :=
    Nat.sub_add_cancel (r i j k)
  have g := congrArg sumT (funext fun i => funext fun j => funext (z i j))
  rw [Myrtle.addT,Myrtle.mulT,size_total,u] at g
  have p : T a b c ≤ sumT T :=
    Nat.le_trans (sumI_ge (T a b) c) (Nat.le_trans (sumI_ge (fun j => sumI (T a j)) b)
      (sumI_ge (fun i => sumI (fun j => sumI (T i j))) a))
  change 6*C R 3 ≤ 5*sumT (extra A) at e
  have v : T a b c = 0 := by omega
  by_cases F : Five A a b c
  · exact F
  have s := z a b c
  unfold size3 extra at s
  unfold Distinct at D
  rw [ite_eq_left D,ite_eq_right F] at s
  change 0<count B a b c at t
  omega

theorem mates (hx : pairs x=0) (p : Parts L x R)
    {f : Fin (d+1) → Fin (d+1)} (M : Matching (rise x R) 0 f) (i : Fin d) :
    ∃ j, i≠j ∧ Xij L i j=4 ∧ ∀ l, l≠j → Xij L i l=0 := by
  have a : i.succ ≠ 0 := Fin.succ_ne_zero _
  have b : f i.succ ≠ 0 := by
    intro q
    have r := M.1 i.succ
    rw [q,(M.2.1 0).mpr rfl] at r
    exact a r.symm
  have e : ∃ j, f i.succ = Fin.succ j := by
    generalize f i.succ = k at b ⊢
    cases k using Fin.cases with
    | zero => exact (b rfl).elim
    | succ j => exact ⟨j,rfl⟩
  obtain ⟨j,jm⟩ := e
  have ij : i≠j := by
    intro h
    apply a; apply (M.2.1 _).mp
    rw [jm,h]
  refine ⟨j,ij,?_,?_⟩
  · rw [← pair_up hx p ij,M.2.2,ite_eq_left ⟨a,jm.symm⟩]
  · intro l lj
    by_cases h : i=l
    · subst l; simp [Xij]
    rw [← pair_up hx p h,M.2.2,jm,ite_eq_right (fun e => lj (Fin.succ_inj.mp e.2))]

end Ternary.Harrier
