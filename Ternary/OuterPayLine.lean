import Ternary.HighFinal

/-! Exterior selection by the three positive positions of each line. -/
namespace Ternary.Active.Refine.Foot.Offset.OuterPay
open Chart Lower Corner Cascade RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

def base (p : Nat) :=
  if p ≤ 1 then 142 else if p = 2 then 111 else if p = 3 then 74 else if p = 4 then 55 else 44

noncomputable def surplusMark (L : List (Box d)) (x : Window d) := count L x - 2

noncomputable def free (L : List (Box d)) (x : Window d) :=
  if crowd L x = 0 then 1 else 0

noncomputable def send (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if count L x = 0 then 0 else
    (base (crowd L x) + 32 * surplusMark L x) * vote L x i

noncomputable def ask (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if count L x = 0 then (if crowd L x = 1 then 258 else 129) * vote L x i else 0

def Good (L : List (Box d)) (K : Window d → Nat) : Prop :=
  ∀ x i, K x ≠ 0 → serves L i x → count L x = 0 →
    allAt i (ask L i) x ≤ allAt i (send L i) x

private theorem prices (p q v : Nat)
    (pos : 1 ≤ p) (pq : p ≤ q) (qv : q ≤ v) (le : p+q+v ≤ 8) :
    258 ≤ base p + base q + base v := by
  unfold base; repeat' first | omega | split

theorem sufficient (h : Double L) (s : serves L i x) (z : count L x = 0)
    (e : crowd L x ≠ 1 ∨ 10 ≤ allAt i (count L) x ∨ allAt i (crowd L) x ≤ 9) :
    allAt i (ask L i) x ≤ allAt i (send L i) x := by
  obtain ⟨a,b,c,u,v,f⟩ := arrange (fun t => crowd L (put x i t)) (axis x i)
  have no := odd_unique h i x s.1.1
  rw [allAt,←f,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at no
  have pos (t) (nz : emptyAt L (put x i t) = 0) :
      1 ≤ crowd L (put x i t) ∧ ask L i (put x i t) = 0 ∧
      base (crowd L (put x i t)) + 32*(count L (put x i t)-2) = send L i (put x i t) := by
    have n : count L (put x i t) ≠ 0 := by unfold emptyAt at nz; split at nz <;> omega
    have q : vote L (put x i t) i = 1 := ite_eq_left (keep s t)
    refine ⟨Nat.le_trans (Nat.le_of_eq q.symm) (sumI_ge _ i),?_⟩
    simp [send,ask,surplusMark,n,q]
  obtain ⟨pa,za,fa⟩ := pos a (by omega)
  obtain ⟨_,zb,fb⟩ := pos b (by omega)
  obtain ⟨_,zc,fc⟩ := pos c (by omega)
  rw [allAt,allAt,←f,←f,put_back,za,zb,zc,←fa,←fb,←fc]
  have la (p) : 44 ≤ base p := by unfold base; repeat' first | omega | split
  have := la (crowd L (put x i a)); have := la (crowd L (put x i b))
  have := la (crowd L (put x i c))
  have q : vote L x i = 1 := ite_eq_left s
  rw [ask,ite_eq_left z,q,Nat.mul_one]
  split
  · rename_i one
    simp only [allAt,←f,put_back,z,one] at e
    rcases e with t|t|t
    · contradiction
    · omega
    have := prices _ _ _ pa u v (by omega)
    omega
  omega

theorem narrow (h : Double L) (s : serves L i x) (z : count L x = 0)
    (e : sumI (component L i) ≤ 3) :
    allAt i (ask L i) x ≤ allAt i (send L i) x := by
  apply sufficient h s z
  have := Refine.pressure x s z
  have := joint_count s
  omega

end Ternary.Active.Refine.Foot.Offset.OuterPay
