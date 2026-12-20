import Ternary.SoloLineStep

namespace Ternary.Active.Refine.Foot.Offset.SoloLine
open Chart Lower Corner
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Prop} {r : Nat}
  {i j k : Fin d} {x : Window d} {a b c : Fin 3}

namespace Board
variable (f : Board L K) {u v w : Fin 3}
include f

private theorem through (s : V L K r x k = 1) (ik : i ≠ k) (q : rank L i = r)
    (t : Triple a b c) (z : axis x i = some a) :
    V L K r x k + V L K r (line x i b) k + V L K r (line x i c) k = 2 := by
  have h := f.cross s ik q t
  unfold line at h; rw [←z,put_back] at h; exact h

private theorem sweep (s : V L K r x i = 1) (ik : i ≠ k) (q : rank L k = r)
    (t : Triple a b c) (z : axis x i = some a) :
    V L K r x k + V L K r (line x i b) k + V L K r (line x i c) k = 2 := by
  have h := f.fan s ik q t
  unfold line at h; rw [←z,put_back] at h; exact h

set_option maxHeartbeats 700000 in
theorem sym (p : Step L K r x i a b c) (t : Step L K r x j u v w)
    (ij : i ≠ j) (onJ : V L K r (line x i b) j = 1) :
    V L K r (line x j v) i = 1 := by
  by_cases goal : V L K r (line x j v) i = 1
  · exact goal
  have off : V L K r (line x j v) i = 0 := by
    have := cap (K:=K) (L:=L) (r:=r) (line x j v) i; omega
  have ri := (veq.mp p.here).2.1
  have rj := (veq.mp t.here).2.1
  have e := f.two t (Ne.symm ij) ri
  rw [off,p.here] at e
  have i2 : V L K r (line x j w) i = 1 := by omega
  have j2 : V L K r (line x i c) j = 0 := by
    have h := f.two p ij rj
    rw [onJ,t.here] at h; omega
  let U := line (line x i c) j v
  have noI : V L K r U i = 0 := by unfold U; rw [move x ij,f.stay,off]
  have noJ : V L K r U j = 0 := by unfold U; rw [f.stay,j2]
  have compare (l) :
      V L K r x l + V L K r (line x i b) l ≤
        V L K r U l + V L K r (line x j v) l + 2*D i l + D j l ∧
      V L K r U l + V L K r (line x j v) l + V L K r x l + D i l ≤ 2*R L r l := by
    by_cases li : l=i
    · subst l; simp [p.here,f.own p.here b,noI,off,D,ij,R,ri]
    by_cases lj : l=j
    · subst l; simp [t.here,f.own t.here v,noJ,onJ,D,li,R,rj]
    by_cases rl : rank L l=r
    · simp only [R,rl,D,li,lj,ite_true,ite_false,Nat.add_zero,Nat.mul_zero]
      have h := f.formula p ij t.here onJ l
      simp only [R,rl,D,li,lj,ite_true,ite_false,Nat.add_zero] at h
      have row := f.sweep onJ (Ne.symm lj) rl t.tr
        (by unfold line; rw [axis_put_other _ _ _ _ ij,t.ax])
      have col := f.sweep i2 (Ne.symm li) rl p.tr
        (by unfold line; rw [axis_put_other _ _ _ _ (Ne.symm ij),p.ax])
      have last := f.through h.2 (Ne.symm lj) rj t.tr
        (by unfold line; rw [axis_put_other _ _ _ _ ij,t.ax])
      simp only [move x (Ne.symm ij)] at col
      have cp := cap (K:=K) (L:=L) (r:=r) (line (line x i b) j v) l
      have cq := cap (K:=K) (L:=L) (r:=r) (line (line x i b) j w) l
      have cu := cap (K:=K) (L:=L) (r:=r) U l
      have c0 := cap (K:=K) (L:=L) (r:=r) x l
      have cv := cap (K:=K) (L:=L) (r:=r) (line x j v) l
      have jrow := f.two t (Ne.symm lj) rl
      by_cases s : V L K r (line x j v) l = 1
      · have l0 := f.through s (Ne.symm li) ri p.tr
          (by unfold line; rw [axis_put_other _ _ _ _ (Ne.symm ij),p.ax])
        simp only [move x (Ne.symm ij)] at l0
        unfold U at *
        omega
      unfold U at *
      omega
    simp [V,D,R,li,lj,rl]
  have lo := sumI_mono (fun l => (compare l).1)
  have hi := sumI_mono (fun l => (compare l).2)
  simp only [sumI_add,sumI_mul,delta,p.high,p.low,t.low] at lo hi
  have := f.slots ri
  have act : ∃ l, V L K r U l = 1 := by
    apply Classical.byContradiction; intro h
    have ze (l) : V L K r U l = 0 := by
      have := cap (K:=K) (L:=L) (r:=r) U l
      have ne : V L K r U l ≠ 1 := fun e => h ⟨l,e⟩
      omega
    rw [funext ze,sumI_zero] at lo; omega
  obtain ⟨l,g⟩ := act
  have neq : i ≠ l := by intro eq; subst l; omega
  have neq' : j ≠ l := by intro eq; subst l; omega
  have a0 : axis U l ≠ none := by
    unfold U line
    rw [axis_put_other _ _ _ _ neq',axis_put_other _ _ _ _ neq]
    exact f.ordinary p.here p.high (veq.mp g).2.1
  have := f.bounds g a0
  omega

end Board
end Ternary.Active.Refine.Foot.Offset.SoloLine
