import Ternary.IbisBallot

/-! Every missing pair is covered in each ballot, even though half-claims choose just one. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

variable {a : Bool}

theorem no_price (P : Block L s i j) (ik : i ≠ k) (jk : j ≠ k)
    (r : Xij L j k = 0) (z : ∀ u, vote L s o f a i u k = 0) :
    side (favor f a i k) (price L o i j k) = 0 := by
  have t := z j
  rw [vote,P.ticket_eq ik jk r] at t; omega

theorem side_cap (p q : Nat) (a : Bool) (x : p ≤ 2) (y : q ≤ 2)
    (u : side a p = 0) (v : side (!a) q = 0) : p+q < 2 := by
  cases a <;> simp [side] at u v <;> omega

theorem missing (M : Matching L s f) (H : Hub L s o) (g : Gap L s i k) (a : Bool) :
    1 ≤ sumI (fun j => vote L s o f a i j k) := by
  by_cases t : 1 ≤ sumI (fun j => vote L s o f a i j k)
  · exact t
  exfalso
  have z (j : Fin d) : vote L s o f a i j k = 0 := by
    have := sumI_ge (fun j => vote L s o f a i j k) j; omega
  have z' (j : Fin d) : vote L s o f a k j i = 0 := (vote_rev M o a k j i).trans (z j)
  have r : Silent L i k := by
    intro j u b
    have t := z j
    rw [vote_loose u,u.ticket_eq,ite_eq_left b] at t; contradiction
  have ik := g.2.2.1
  by_cases p : i=s
  · subst i
    have q := match_block M k ik.symm
    have c := free_of_ne (show free L s ≠ 0 by rw [(match_marks M).2]; decide)
    have w := no_price q ik.symm q.right ((Xij_symm L _ _).trans (c _)) z'
    rw [price_hot (q.center_hot H r.rev c)] at w
    simp [side] at w
  have u := match_block M i p
  by_cases q : k=s
  · subst k
    have c := free_of_ne (show free L s ≠ 0 by rw [(match_marks M).2]; decide)
    have w := no_price u ik u.right ((Xij_symm L _ _).trans (c _)) z
    rw [price_hot (u.center_hot H r c)] at w
    simp [side] at w
  have v := match_block M k q
  have jk := u.gap_out g.2.2.2
  have li := v.gap_out g.rev.2.2.2
  have jl : f i ≠ f k := by
    intro e; exact ik ((M.1 i).symm.trans ((congrArg f e).trans (M.1 k)))
  have x := no_price u ik jk (v.other_zero _ jl) z
  have y := no_price v ik.symm li (u.other_zero _ jl.symm) z'
  rw [favor_reverse M ik g.2.2.2 a] at y
  exact Nat.not_lt_of_ge (u.joint v H ik jk li jl r)
    (side_cap _ _ _ (price_cap ..) (price_cap ..) x y)

end Ternary.Ibis
