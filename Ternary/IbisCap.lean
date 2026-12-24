import Ternary.IbisBill

/-! Both ballots share the same support and its actual number of occurrences. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

theorem support (M : Matching L s f) (p : Xij L i j ≠ 0) :
    i ≠ s ∧ j = f i ∧ Xij L i j = 4 := by
  rw [M.2.2] at p ⊢
  split at p
  · next t => rw [ite_eq_left t]; exact ⟨t.1,t.2,rfl⟩
  contradiction

theorem match_vote (P : Block L s i j) (Q : Block L s j i)
    (ik : i ≠ k) (jk : j ≠ k) (o : Fin d → Z) (f : Fin d → Fin d) (a : Bool) :
    vote L s o f a i j k = side (favor f a i k) (price L o i j k) := by
  have b : ¬ Block L s k j := by
    intro t
    exact t.heavy (Q.other_zero k ik.symm)
  have z : ticket L s o k j i = 0 := by
    unfold ticket
    rw [ite_eq_right (fun t => b t.1),ite_eq_right (fun t => Q.heavy t.1.c),
      ite_eq_right (fun t => b t.1)]
  rw [vote,P.ticket_eq ik jk (Q.out k ik.symm),z]; simp [side]

theorem paid_pair (H : Hub L s o) (M : Matching L s f)
    (r : Distinct i j k) (p : Xij L i j ≠ 0) :
    both L s o f i j k ≤ 6*size3 L i j k := by
  obtain ⟨u,e,sz⟩ := support M p
  have P : Block L s i j := e.symm ▸ match_block M i u
  have Q : Block L s j i := by
    have q := match_block M j P.right
    rwa [e,M.1,← e] at q
  have q : Xij L j i = 4 := (Xij_symm L _ _).trans sz
  obtain ⟨a,b,c⟩ := price_pos P Q H sz r.2.1 r.2.2
  obtain ⟨x,y,z⟩ := price_pos Q P H q r.2.2 r.2.1
  rw [c12 L j i k] at x y z
  have eq (v : Bool) : bill (vote L s o f v) i j k =
      charge (side (favor f v i k) (price L o i j k))
        (side (favor f v i k) (price L o j i k)) 0 := by
    have t : favor f v j k = favor f v i k := by unfold favor; rw [e,root_eq M]
    rw [bill,match_vote P Q r.2.1 r.2.2,match_vote Q P r.2.2 r.2.1,vote_end p,t]
  unfold Distinct at r
  rw [both,eq,eq,show favor f false i k = !(favor f true i k) from favor_not f true i k,
    size3,ite_eq_left r]
  exact two_prices _ _ _ _ (price_cap ..) (price_cap ..) a b c x y z

theorem ballot_cap (H : Hub L s o) (M : Matching L s f) (i j k : Fin d) :
    both L s o f i j k ≤ 6*size3 L i j k := by
  by_cases r : Distinct i j k
  · by_cases p : Xij L i j = 0
    · by_cases q : Xij L i k = 0
      · by_cases t : Xij L j k = 0
        · have U : Loose L i j k := ⟨r.1,r.2.1,r.2.2,p,q,t⟩
          unfold both
          have := loose_bill U H f true
          have := loose_bill U H f false
          omega
        rw [both12 M o i j k,both23 M o j i k,size12 L i j k,size23 L j i k]
        exact paid_pair H M ⟨r.2.2,r.1.symm,r.2.1.symm⟩ t
      rw [both23 M o i j k,size23 L i j k]
      exact paid_pair H M ⟨r.2.1,r.1,r.2.2.symm⟩ q
    exact paid_pair H M r p
  have u : ¬Distinct j i k := by unfold Distinct at *; grind
  have v : ¬Distinct i k j := by unfold Distinct at *; grind
  simp [both,bill,diag r,diag u,diag v,charge]

end Ternary.Ibis
