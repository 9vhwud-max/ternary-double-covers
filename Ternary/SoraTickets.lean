import Ternary.SoraFork

/-! Directed tickets for absent rank-two edges, with a single common currency. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

noncomputable def ticket (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (i j k : Fin d) : Nat := by
  classical
  exact if Block L s i j ∧ i ≠ k ∧ j ≠ k ∧ Xij L j k = 0 then price L o i j k
    else if Loose L i j k ∧ Active L i j k then 1
    else if Block L s i j ∧ Block L s k j ∧ i ≠ k ∧ 2 ≤ count L i j k then 1 else 0

noncomputable def receipts (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (i k : Fin d) : Nat := sumI fun j => ticket L s o i j k

theorem Block.ticket_eq (P : Block L s i j) (ik : i ≠ k) (jk : j ≠ k) (off : Xij L j k = 0) :
    ticket L s o i j k = price L o i j k := by
  unfold ticket; rw [ite_eq_left ⟨P,ik,jk,off⟩]

theorem Block.paid (P : Block L s i j) (ik : i ≠ k) (jk : j ≠ k) (off : Xij L j k = 0) :
    price L o i j k ≤ receipts L s o i k := by
  rw [← P.ticket_eq ik jk off]
  exact sumI_ge (fun m => ticket L s o i m k) j

theorem Loose.ticket_eq (U : Loose L i j k) (s : Fin d) (o : Fin d → Z) :
    ticket L s o i j k = @ite Nat (Active L i j k) (Classical.propDecidable _) 1 0 := by
  have h : ¬ Block L s i j := fun p => by have := p.size; have := U.a; omega
  unfold ticket
  rw [ite_eq_right (fun e => h e.1)]
  split
  · next t => rw [ite_eq_left t.2]
  · next t => rw [ite_eq_right (fun a => t ⟨U,a⟩),ite_eq_right (fun e => h e.1)]

theorem Loose.paid (U : Loose L i j k) (s : Fin d) (o : Fin d → Z) (a : Active L i j k) :
    1 ≤ receipts L s o i k := by
  have t : ticket L s o i j k ≤ receipts L s o i k := sumI_ge (fun m => ticket L s o i m k) j
  rwa [U.ticket_eq,ite_eq_left a] at t

theorem quiet_or_paid (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i k : Fin d) :
    Silent L i k ∨ 2 ≤ receipts L s o i k + receipts L s o k i := by
  by_cases h : 2 ≤ receipts L s o i k + receipts L s o k i
  · exact .inr h
  left; intro j U a
  have := U.paid s o a; have := U.rev.paid s o a.rev; omega

def Eligible (L : List (Box d)) (s i : Fin d) : Prop :=
  (i=s ∧ ∀ k, Xij L s k = 0) ∨ ∃ j, Block L s i j

def Gap (L : List (Box d)) (s i k : Fin d) : Prop :=
  Eligible L s i ∧ Eligible L s k ∧ i ≠ k ∧ Xij L i k = 0

theorem Gap.rev (g : Gap L s i k) : Gap L s k i :=
  ⟨g.2.1,g.1,g.2.2.1.symm,(Xij_symm L _ _).trans g.2.2.2⟩

theorem Block.gap_out (P : Block L s i j) (q : Xij L i k = 0) : j ≠ k := by
  intro e; subst k; have := P.size; omega

theorem Block.sibling_paid (P : Block L s i j) (Q : Block L s k j)
    (H : Hub L s o) (ik : i ≠ k) (z : Silent L i k) : 1 ≤ receipts L s o i k := by
  have t : ticket L s o i j k ≤ receipts L s o i k := sumI_ge (fun m => ticket L s o i m k) j
  have d : Xij L j k ≠ 0 := by rw [Xij_symm]; exact Q.heavy
  unfold ticket at t
  rw [ite_eq_right (fun r => d r.2.2.2),ite_eq_right (fun r => P.heavy r.1.a),
    ite_eq_left ⟨P,Q,ik,P.fork_cost Q H ik z⟩] at t
  exact t

theorem Gap.funded (g : Gap L s i k) (H : Hub L s o) :
    2 ≤ receipts L s o i k + receipts L s o k i := by
  rcases quiet_or_paid L s o i k with z|r
  · have ik := g.2.2.1
    rcases g.1 with ⟨e,t⟩|⟨j,P⟩
    · subst i
      rcases g.2.1 with ⟨q,_⟩|⟨l,Q⟩
      · exact (ik q.symm).elim
      · have u := Q.paid (o := o) Q.left Q.right ((Xij_symm L _ _).trans (t l))
        rw [price_hot (Q.center_hot H z.rev t)] at u; omega
    · have jk := P.gap_out g.2.2.2
      rcases g.2.1 with ⟨e,t⟩|⟨l,Q⟩
      · subst k
        have u := P.paid (o := o) ik jk ((Xij_symm L _ _).trans (t j))
        rw [price_hot (P.center_hot H z t)] at u; omega
      · have li := Q.gap_out g.rev.2.2.2
        by_cases e : j=l
        · subst l
          exact Nat.add_le_add (P.sibling_paid Q H ik z) (Q.sibling_paid P H ik.symm z.rev)
        · have u := P.paid (o := o) ik jk (Q.other_zero j e)
          have := Q.paid (o := o) ik.symm li (P.other_zero l (Ne.symm e))
          have := P.joint Q H ik jk li e z; omega
  · exact r

end Ternary.Sora
