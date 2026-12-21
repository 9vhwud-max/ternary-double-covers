import Ternary.AuroraPay

namespace Ternary.AuroraPay
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Surge
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
set_option maxHeartbeats 1000000

private theorem boosted (w : Five L) (g : Gold L i x) (no : ¬ Clear L i x) :
    allAt i (crowd L) x + 2 ≤ 12 + allAt i (bonus L) x := by
  obtain ⟨u,p⟩ := g.2
  let y := put x i u
  obtain ⟨j,ne,q,star⟩ : ∃ j, i ≠ j ∧ component L i j = 1 ∧ axis x j = none := by
    apply Classical.byContradiction;intro h
    exact no (fun j ne q a => h ⟨j,ne,q,a⟩)
  have r : Path L i j ∧ Path L j i := by unfold component at q;split at q <;> grind
  obtain ⟨even,yes⟩ := rivalry w p.1 ne r
  have rv : rival L i y j = 1 := ite_eq_left ⟨r.2,even,yes⟩
  have s : serves L i y := p.1.1
  have z : count L y = 0 := p.1.2.1
  have k : crowd L y = 1 := p.1.2.2.1
  have b : sumI (rival L i y) = 4 := p.1.2.2.2.1
  have cost (v) : vote L (put y i v) j ≤ bonus L (put y i v) := by
    by_cases a : serves L j (put y i v)
    · have e : axis (put y i v) j = none := by
        simp only [y,put_twice,axis_put_other _ _ _ _ ne,star]
      have f : count L (put y i v) ≠ 0 := by
        have bad : v ≠ u := by
          intro h;subst v
          simp only [y,put_twice] at a
          have m := a.1.1;omega
        have h := p.2.1
        rw [axis_put_self] at h
        cases v with
        | none => exact (bad h.symm).elim
        | some v => rw [show count L (put y i (some v)) = 2 from pos_of_pure p v];decide
      simp [vote,a,bonus,f,show ∃ k, serves L k (put y i v) ∧ axis (put y i v) k = none from ⟨j,a,e⟩]
    simp [vote,a]
  have c : allAt i (fun t => vote L t j) y ≤ allAt i (bonus L) y :=
    Nat.add_le_add (cost none)
      (Nat.add_le_add (Nat.add_le_add (cost (some 0)) (cost (some 1))) (cost (some 2)))
  have line (l) : allAt i (fun t => vote L t l) y + 2 * (if l=j then 1 else 0) ≤
      4 * vote L y l + 2 * rival L i y l + allAt i (bonus L) y * (if l=j then 1 else 0) := by
    by_cases t : l=j
    · subst l;simp only [rv,ite_true,Nat.mul_one];omega
    simpa only [t,ite_false,Nat.mul_zero,Nat.add_zero] using voice y s z l
  have a := sumI_mono line
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul,sumI_delta,b,
    show sumI (vote L y) = 1 from k] at a
  have e : sumI (fun l => allAt i (fun t => vote L t l) y) = allAt i (crowd L) y := by
    simp only [crowd,allAt,sum4,sum3,sumI_add]
  rw [e] at a
  simp only [y,allAt,put_twice] at a ⊢
  omega

private theorem extra (L : List (Box d)) (x : Window d) :
    Front.rich L x + bonus L x ≤ crowd L x := by
  unfold bonus;split
  · rename_i u
    obtain ⟨n,j,s,t⟩ := u
    have no : ¬ Gold L j x := by
      intro g
      have e := (step_gold g).2
      rw [←t,put_back] at e;contradiction
    have f (k) : HubBox.g L x k + (if k=j then 1 else 0) ≤ vote L x k := by
      by_cases q : k=j
      · subst k;simp [HubBox.g,no,vote,s]
      by_cases g : Gold L k x
      · simp [HubBox.g,q,g,vote,(step_gold g).1]
      simp [HubBox.g,q,g]
    have m := sumI_mono f
    rw [sumI_add,sumI_delta] at m
    exact m
  rw [Nat.add_zero]
  exact Nat.le_trans (Front.subset L x) (limited L x)

private theorem lone (g : Gold L i x) (z : count L x = 0) : crowd L x = 1 := by
  obtain ⟨v,p⟩ := g.2
  have n : axis x i = none := by
    cases r : axis x i with
    | none => rfl
    | some k =>
      have l := pos_of_pure p k
      rw [put_twice,←r,put_back] at l;omega
  have l := p.2.1
  rw [axis_put_self] at l
  have f := p.1.2.2.1
  rw [l,←n,put_back] at f;exact f


theorem full4 (a : tops L x = 4) (k : crowd L x = 4) : Full L x := by
  have le : tops L x ≤ Front.rich L x := by
    apply sumI_mono;intro j
    by_cases g : Gold L j x <;> simp [Top,g] <;> split <;> decide
  have := Front.subset L x
  have := limited L x
  unfold Full;omega

private theorem clear_check {x : Window d} (w : Five L) (j : Joint L i x) :
    Clear L i x := by
  apply Classical.byContradiction;intro n
  have g := j.1
  have m := boosted w g n
  obtain ⟨u,p⟩ := g.2
  obtain ⟨v,r,t,z,nd,nm,nr,nt,nz,tm,pat⟩ := p.1.2.2.2.2
  simp only [put_twice] at nm nr nt nz tm pat
  have atStar : v = none := by
    cases v with
    | none => rfl
    | some k =>
      have := pos_of_pure p k
      rw [put_twice] at this;omega
  subst v
  have ord (f : Window d → Nat) : allAt i f x =
      f (put x i none) + f (put x i r) + f (put x i t) + f (put x i z) := by
    cases r <;> cases t <;> cases z <;> simp [List.nodup_cons] at nd
    exact reorder ⟨nd.1.1,nd.1.2,nd.2⟩ (fun u => f (put x i u))

  let top := fun y => if tops L y = 4 ∧ crowd L y = 4 then 1 else 0
  have high : (allAt i (quoteAt L) x = 24 ∧ 1 ≤ allAt i top x) ∨
      (allAt i (quoteAt L) x = 28 ∧ allAt i (Junction.steps L) x = 2) := by
    rcases j.2.2 with ⟨q,u,p⟩ | p
    · left;refine ⟨q.2,?_⟩
      have k : top (put x i u) = 1 := ite_eq_left p
      cases u with
      | none => simp only [allAt,sum4,k];omega
      | some u =>
        rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
          simp only [allAt,sum4,sum3,k] <;> omega
    exact .inr ⟨p.1,p.2.1⟩
  have cap (u) : bonus L (put x i u) + top (put x i u) ≤ 1 := by
    by_cases q : tops L (put x i u) = 4 ∧ crowd L (put x i u) = 4
    · have b := extra L (put x i u)
      have c := full4 q.1 q.2
      unfold Full at c;simp [top,q];omega
    simp [top,q,bonus];split <;> decide
  have b (u) (k : crowd L (put x i u) = 3) : bonus L (put x i u) = 0 := by
    have eq : Full L (put x i u) := Classical.byContradiction (fun v => j.2.1 ⟨u,k,v⟩)
    have := extra L (put x i u)
    unfold Full at eq;omega
  have c := cap t;have d := cap z
  rw [ord,ord,show bonus L (put x i none) = 0 by simp [bonus,nm]] at m
  simp only [ord,show top (put x i none) = 0 by simp [top,tm]] at high
  rcases pat with ⟨l,a,v⟩ | ⟨l,a,v⟩ | ⟨l,a,v⟩ | ⟨l,a,v⟩
  all_goals simp [quoteAt,Junction.steps,nm,nr,nt,nz,l,a,v,Front.tariff,step] at high
  · rw [b _ l,b _ a] at m;omega
  rw [b _ l] at m
  have r0 : top (put x i r) = 0 := by simp [top,l]
  omega

theorem dominance (h : Double L) (w : Five L) (x : Window d) :
    debit L x ≤ 12 * bright L x := by
  by_cases e : ∃ i, Joint L i x
  case neg =>
    have z (i) : ¬Joint L i x := fun q => e ⟨i,q⟩
    simp [debit,Q,z,sumI_zero]
  obtain ⟨i,p⟩ := e
  have a : ∃ i, Gold L i x ∧ Clear L i x := ⟨i,p.1,clear_check w p⟩
  have b : Q L x ≤ Front.rich L x := by
    apply sumI_mono;intro j
    by_cases q : Joint L j x
    · simp [q,q.1]
    simp [q]
  have r := Front.subset L x
  have t := limited L x
  have pos (d : crowd L x = 3 ∨ crowd L x = 4) : count L x = 2 := by
    apply positive h p.1.1.1
    intro z
    obtain ⟨u,g⟩ := p.1.2
    have m : axis x i = none := by
      cases v : axis x i with
      | none => rfl
      | some k =>
        have l := pos_of_pure g k
        rw [put_twice,←v,put_back] at l;omega
    have q := g.2.1
    rw [axis_put_self] at q
    have f := g.1.2.2.1
    rw [q,←m,put_back] at f;omega
  unfold debit
  split
  · rename_i e
    have d : crowd L x = 3 ∨ crowd L x = 4 := .inl e.1
    rw [bright,ite_eq_left ⟨pos d,d,a⟩];omega
  split
  · rename_i e
    have d : crowd L x = 3 ∨ crowd L x = 4 := .inr e.1
    rw [bright,ite_eq_left ⟨pos d,d,a⟩];omega
  exact Nat.zero_le _

theorem noJoint (h : Double L) (w : Five L) (no : ∀ i x, ¬Joint L i x) :
    census 1 1 (Junction.bill L) + 3 * census 1 1 (dark L) + 3 * census 1 1 (Junction.large L) ≤
      3 * 4^d := by
  have z : debit L = fun _ => 0 := by
    funext x;simp [debit,Q,no,sumI_zero]
  have := joint_price h w
  rw [z,census_const,Nat.zero_mul] at this
  omega

theorem surplus (h : Double L) (w : Five L) :
    660*4^d + 1140*census 1 1 (dark L) + 60*census 1 1 (Junction.large L) +
      420*census 1 1 (residue L) < 720*(2^d*L.length) + census 1 1 (debit L) := by
  have := joint_price h w
  have := reserve h w
  have := compulsory h
  omega

theorem ratio (h : Double L) (w : Five L)
    (limit : census 1 1 (debit L) ≤ 3 * 4^d) :
    73 * 2^d < 80 * L.length := by
  have := surplus h w
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 73,Nat.mul_left_comm _ 80,
    ←Nat.mul_pow,show 2*2=4 by rfl]
  omega

theorem clean_ratio (h : Double L) (w : Five L) (no : ∀ i x, ¬Joint L i x) :
    11 * 2^d < 12 * L.length := by
  have := noJoint h w no
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 11,Nat.mul_left_comm _ 12,
    ←Nat.mul_pow,show 2*2=4 by rfl]
  omega

end Ternary.AuroraPay
