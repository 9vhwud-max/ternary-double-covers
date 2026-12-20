import Ternary.AdaptFork

/-! Reserve surviving every first-direction ticket packing. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x : Window d}

/-- Price a ticket only up to one unit at any one point. -/
noncomputable def clip (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  min 60 (bank L A x)

theorem clipped (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    60 * need L A x ≤ 60 * stuck L A x + paid (ticket L A) (clip L A) x := by
  have h : need L A x ≤ 1 := by
    have := outside_odd (L:=L) (A:=A) x
    unfold need emptyAt; split <;> simp <;> omega
  by_cases t : ∃ i, ticket L A i x ≠ 0 ∧ ∃ u, 60 ≤ bank L A (put x i u)
  · obtain ⟨i,p,u,e⟩ := t
    have g := all_ge i (clip L A) x u
    rw [show clip L A (put x i u) = 60 from Nat.min_eq_left e] at g
    have v := Nat.mul_le_mul_right (allAt i (clip L A) x) (show 1 ≤ ticket L A i x by omega)
    rw [Nat.one_mul] at v
    have b : 60 ≤ paid (ticket L A) (clip L A) x :=
      Nat.le_trans (Nat.le_trans g v) (sumI_ge
        (fun j => ticket L A j x * allAt j (clip L A) x) i)
    omega
  have eq : paid (ticket L A) (clip L A) x = paid (ticket L A) (bank L A) x := by
    apply congrArg sumI; funext i
    by_cases a : ticket L A i x = 0
    · simp [a]
    have f (u) : clip L A (put x i u) = bank L A (put x i u) :=
      Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (fun e => t ⟨i,a,u,e⟩)))
    simp only [allAt,sum4,sum3,f]
  rw [eq]; unfold stuck; split <;> omega

def Quiet (L : List (Box d)) (x : Window d) :=
  ¬ ∃ i, field L i x % 2 = 1 ∧ ∃ u, count L (put x i u) = 0

noncomputable def cash (L : List (Box d)) (x : Window d) :=
  if Quiet L x then 60 * (count L x - 1) else 60 * (count L x - 4)

private theorem unclaimed (cov : Double L) (x : Window d) (e : Quiet L x) :
    load (ticket L A) x = 0 ∧ degree L A x = 0 := by
  have p (B : Fin d → Prop) (i : Fin d) : bit L B x i = 0 := by
    have n : ¬ Live L B i x := fun a => e ⟨i,a.1.2.1,a.2⟩
    simp [bit,n]
  have h := sumI_mono (ticket_bound (A:=A) cov x)
  rw [funext (p _),sumI_zero] at h
  exact ⟨Nat.eq_zero_of_le_zero h,by rw [degree,funext (p _),sumI_zero]⟩

theorem cash_price (cov : Double L) (c : Cut41 L A) (x : Window d) :
    cash L x + load (ticket L A) x * clip L A x ≤ bank L A x := by
  have a := outside_odd (L:=L) (A:=A) x
  unfold cash; split
  · rename_i q
    obtain ⟨z,t⟩ := unclaimed (A:=A) cov x q
    rw [z,Nat.zero_mul,Nat.add_zero]
    unfold bank
    by_cases v : active L A x = 1
    · have := idle_bonus v t; omega
    rw [show Y L A x = 1 by omega,Nat.one_mul]; omega
  have r := Nat.mul_le_mul_right (clip L A x) (congestion cov c.2 x)
  rw [Nat.one_mul] at r
  apply Nat.le_trans (Nat.add_le_add_left r _)
  by_cases u : 4 ≤ count L x
  · have b : 60 * (count L x - 3) ≤ bank L A x := by
      unfold bank
      by_cases v : active L A x = 1
      · have := heavy_bonus v u; omega
      rw [show Y L A x = 1 by omega,Nat.one_mul]; omega
    unfold clip; omega
  unfold clip; omega

theorem unclaimed_hole (cov : Double L) (z : count L x = 0) (a : active L A x = 1) :
    load (ticket L A) x = 0 := by
  have t (i) : allAt i (ticket L A i) x = 0 := by
    by_cases p : Live L (fun j => ¬ A j) i x
    · obtain ⟨u,v,w,_,_,perm⟩ := arrange (fun _ => 0) (axis x i)
      have r := odd_unique cov i x p.1.2.1
      rw [allAt,←perm,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at r
      rw [allAt,←perm,put_back]
      simp only [ticket,Y,a,Nat.sub_self,Nat.zero_mul,owner,
        show emptyAt L (put x i u) = 0 by omega,
        show emptyAt L (put x i v) = 0 by omega,
        show emptyAt L (put x i w) = 0 by omega,Nat.mul_zero,Nat.add_zero]
    have b := ticket_bound (A:=A) cov x i
    simp [bit,p] at b
    exact b
  rw [load,funext t,sumI_zero]

end Ternary.Active.Refine.Cascade.ForkCount
