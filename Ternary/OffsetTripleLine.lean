import Ternary.OffsetTripleStrict
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

noncomputable def extra (L : List (Box d)) (i : Fin d) (x : Window d) := by
  classical
  exact if serves L i x ∧ count L x = 0 ∧ crowd L x = 1 ∧ Late L x then 1 else 0

private theorem leak (h : Double L) (hi : serves L i x) (z : count L x = 0)
    (one : crowd L x = 1) (ns : axis x i ≠ none) : extra L i x = 1 := by
  classical
  have eq : many L (rank L) i x = 1 := by
    rw [←one]
    change sumI (fun j => if rank L j = rank L i then field L j x % 2 else 0) = sumI (vote L x)
    apply congrArg sumI
    funext j
    by_cases e : serves L j x
    · have b := Nat.le_antisymm (e.1.2 i hi.1.1) (hi.1.2 j e.1.1)
      simp [vote,e,b,e.1.1]
    by_cases b : rank L j = rank L i
    · have f : field L j x % 2 ≠ 1 := by
        intro c
        exact e ⟨⟨c,fun k hk => by rw [b]; exact hi.1.2 k hk⟩,axis x j,by rw [put_back,z]⟩
      simp [vote,e,b]; omega
    simp [vote,e,b]
  apply ite_eq_left
  refine ⟨hi,z,one,i,hi.1,eq,?_⟩
  apply Classical.byContradiction; intro no
  have ht (j) : term L x j % 2 = (0:Nat)%2 := by
    by_cases e : j=i
    · subst j; simp [term,ns]
    have no2 : field L j x % 2 ≠ 1 := by
      intro f
      rcases Nat.eq_or_lt_of_le (hi.1.2 j f) with b|b
      · have hb : serves L j x := ⟨⟨f,fun k hk => by rw [←b]; exact hi.1.2 k hk⟩,axis x j,by rw [put_back,z]⟩
        have u : sumI (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0)) ≤ crowd L x := by
          apply sumI_mono; intro k
          by_cases q : k=i
          · subst k; simp [vote,hi,Ne.symm e]
          by_cases r : k=j
          · subst k; simp [vote,hb,e]
          simp [q,r]
        rw [sumI_add,sumI_delta,sumI_delta,one] at u; omega
      exact no ⟨j,f,b⟩
    unfold term; split <;> omega
  have zero : carry L x = 0 := by
    have := mod_sum (g:=fun _ => 0) ht; rw [sumI_zero] at this; exact this
  have hc : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [z,zero] at hc; contradiction

/-- All singleton marks on this axis, including repetitions. -/
def singleMarks (L : List (Box d)) (i : Fin d) (x : Window d) :=
  total L fun b => (1-isPair (axis b i)) * oddHit x b

theorem marks (L : List (Box d)) (i : Fin d) (x : Window d) :
    allAt i (singleMarks L i) x = 2*count L (put x i none) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    obtain ⟨n,e⟩ := factor x b i
    have p : (1-isPair (axis b i))*allAt i (fun t => oddHit t b) x = 2*oddHit (put x i none) b := by
      cases y : axis b i with
      | omitOne v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
          simp [isPair,oddHit,e,y,overlap,Side.hit] <;> omega
      | one v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
          simp [isPair,allAt,sum4,sum3,oddHit,e,y,overlap,Side.hit] <;> omega
    simp only [allAt,sum4,sum3,singleMarks,count,total_cons,Nat.mul_add] at ih p ⊢
    omega

private theorem estimate (N W S B E : Cut → Nat)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u % 2 = 0)
    (hm : sum4 N % 4 = 2)
    (hw : ∀ u, 12 ≤ W u ∧ W u ≤ 60)
    (hs : ∀ u, S u = 0 ∨ (S u = 1 ∧ W u = 60 ∧ 0 < N u))
    (ha : ∃ a, N a = 0)
    (hl : ∀ u, N u = 0 → W u ≤ 30 ∨ u=none ∨ E u = 1)
    (base : sum4 (fun u => (5+2*S u)*W u) ≤ 5*sum4 (fun u => N u*W u) + 5*sum4 B) :
    sum4 (fun u => 2*W u + (40+4*N u)*S u) + 6*N none ≤
      2*sum4 (fun u => N u*W u) + 2*sum4 B + 12*sum4 E := by
  obtain ⟨a,za⟩ := ha
  obtain ⟨b,c,v,_,_,e⟩ := arrange W a
  have en := e N
  rw [za] at en
  have hb := hn b
  have hc := hn c
  have hv := hn v
  have nb : 2 ≤ N b := by omega
  have nc : 2 ≤ N c := by omega
  have nv : 2 ≤ N v := by omega
  have receipt (u) (h : 2 ≤ N u) :
      2*W u + (40+4*N u)*S u + 24*N u ≤ 2*(N u*W u) + 24 := by
    have a := (hw u).1
    have eq : (N u-1)*W u + W u = N u*W u := by rw [← Nat.succ_mul, show (N u-1).succ=N u by omega]
    have t := Nat.mul_le_mul_left (N u - 1) a
    rw [Nat.mul_comm _ 12] at t
    rcases hs u with he|⟨he,f,_⟩
    · rw [he]; omega
    rw [he,f,Nat.mul_comm _ 60]; omega
  have db := receipt b nb
  have dc := receipt c nc
  have dv := receipt v nv
  have sa : S a=0 := by have := hs a; omega
  have wa := hw a
  have hst := hn none
  rw [←e,←e,sa,za]
  by_cases heavy : 10 ≤ sum4 N
  · omega
  have ok : 6*N none ≤ 12*sum4 E ∨ W a ≤ 30 := by
    have := e E
    rcases hl a za with small|q|late
    · exact .inr small
    · rw [←q,za]; exact .inl (Nat.zero_le _)
    · exact .inl (by omega)
  rcases ok with ok|ok
  · have id (u) (p : N u = 2) :
        5*(2*W u + (40+4*N u)*S u) = 2*((5+2*S u)*W u) := by
      rcases hs u with z|⟨z,t,_⟩
      · rw [z]; omega
      rw [z,t,p]
    have := id b (by omega)
    have := id c (by omega)
    have := id v (by omega)
    rw [←e,←e,sa,za] at base
    omega
  omega

noncomputable def debit (L : List (Box d)) (i : Fin d) (x : Window d) :=
  2*pay L i x + ((40+4*count L x)*single L x + 3*singleMarks L i x)*vote L x i

theorem marked_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (debit L i) c ≤
      2*allAt i (fun t => count L t * pay L i t) c + 2*allAt i (bill L i) c +
      12*allAt i (extra L i) c := by
  classical
  by_cases hi : serves L i c
  · have hm := Corner.line_mod h c i
    rw [hi.1.1] at hm
    have key := estimate (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
      (fun u => single L (put c i u)) (fun u => bill L i (put c i u))
      (fun u => extra L i (put c i u)) (on_line h i c) hm
      (fun u => by
        have := min_pay (Refine.weight w (keep hi u))
        exact ⟨this.1,this.2.1⟩)
      (fun u => by
        have t := Refine.weight w (keep hi u)
        unfold single; split
        · next e =>
          have eq : crowd L (put c i u) = 1 := by omega
          exact .inr ⟨rfl,by rw [t.1,eq],e.1⟩
        · exact .inl rfl)
      hi.2 (fun u z => by
        have t := Refine.price (Refine.weight w (keep hi u))
        by_cases v : u=none
        · exact .inr (.inl v)
        by_cases o : crowd L (put c i u) = 1
        · exact .inr (.inr (leak h (keep hi u) z o (by rw [axis_put_self]; exact v)))
        exact .inl (by omega))
      (billed_line h w i c)
    have g := marks L i c
    have f (u) : vote L (put c i u) i = 1 := ite_eq_left (keep hi u)
    simp only [allAt,sum4,sum3,debit,f,Nat.mul_one] at g key ⊢; omega
  have z (u) : ¬serves L i (put c i u) := by
    intro hu; apply hi
    simpa only [put_twice,put_back] using keep hu (axis c i)
  simp [allAt,sum4,sum3,debit,pay,vote,z]

end Ternary.Active.Refine.Foot.Offset
