import Ternary.SoraPrices

/-! Siblings competing for their common mate on a three-axis projection. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def fork (i j k : Fin d) (b : Box d) := layers i j k b + pair k j b

theorem Block.fork_only (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (hb : b ∈ L) (e : pairs b ≠ 1) :
    fork i j k b = if pairs b = wide b i + wide b j + wide b k then 1 else 0 := by
  have r := H.positive hb
  have x : ¬ (pairs b = 2 ∧ wide b i = 1 ∧ wide b k = 1) :=
    fun a => forbid ik (P.out k Q.ne) hb a.1 a.2.1 a.2.2
  have := wide_bit b i; have := wide_bit b j; have := wide_bit b k
  unfold fork layers pair cube; split <;> split <;> split <;> split <;> omega

theorem Block.fork_row (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (v w : Z) : row L i k j v w = face L (fork i j k) i k v w := by
  apply same; intro b hb
  rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun a => a.elim P.ne.symm Q.ne.symm)]
  have y : ¬ (pairs b = 1 ∧ wide b j = 1) := by
    rintro ⟨a,c⟩; have := H.thin hb a P.right; omega
  have := wide3 b P.ne ik Q.ne.symm
  have := wide_bit b i; have := wide_bit b k
  rcases wide_bit b j with p|p
  · simp [fork,layers,pair,cube,p]
  · have q : fork i j k b = if pairs b = wide b i + wide b k + 1 then 1 else 0 := by
      unfold fork layers pair cube; split <;> split <;> split <;> split <;> omega
    rw [q,p]; split <;> simp

theorem Block.fork_stripe (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (v u w : Z) : row L i k j v w % 2 =
      total L (fun b => fork i j k b * touch b i v * miss b j u * touch b k w) % 2 := by
  have q : Quiet L s i j k :=
    ⟨fun e => (P.left e).elim,fun e => (P.right e).elim,fun e => (Q.left e).elim⟩
  have t := after_even H P.ne ik Q.ne.symm q v u w (fork i j k)
    (fun _ hb => P.fork_only Q H ik hb) (fun b _ e => by simp [fork,layers,pair,cube,e])
  have e : face L (fork i j k) i k v w =
      total L (fun b => fork i j k b * touch b i v * touch b k w * touch b j u) +
      total L (fun b => fork i j k b * touch b i v * miss b j u * touch b k w) := by
    unfold face; rw [← total_plus]
    apply same; intro b _
    rw [Nat.mul_right_comm _ (miss b j u),← Nat.left_distrib,split_hit,Nat.mul_one]
  rw [P.fork_row Q H ik]; omega

def strip (L : List (Box d)) (i j k : Fin d) (v u w : Z) :=
  total L (fun b => pair i j b * touch b i v * miss b j u * touch b k w)

theorem Block.fork_plain (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) {u : Z} (e : absent L (cube i j k) j u = 0) (v w : Z) :
    row L i k j v w % 2 = (strip L i j k v u w + strip L k j i w u v) % 2 := by
  rw [P.fork_stripe Q H ik v u w]
  unfold strip; rw [← total_plus]
  apply congrArg (· % 2); apply same; intro b hb
  have x := term hb (fun b => cube i j k b * miss b j u)
  change cube i j k b * miss b j u ≤ absent L (cube i j k) j u at x
  rw [e] at x
  have q : cube i j k b * touch b i v * miss b j u = 0 := by
    rw [Nat.mul_right_comm,Nat.eq_zero_of_le_zero x,Nat.zero_mul]
  unfold fork layers
  simp only [Nat.add_mul,q,Nat.add_zero]
  rw [Nat.mul_right_comm (pair k j b) (touch b i v),
      Nat.mul_right_comm (pair k j b * miss b j u),
      Nat.mul_right_comm (pair k j b) (miss b j u)]


theorem Block.strip_one (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    {v : Z} (hv : v ≠ o i) (u : Z) : sum3 (strip L i j k v u) = 1 := by
  let F := fun b => pair i j b * touch b i v * miss b j u
  have p : total L F = 1 := P.one_per_stripe H v hv u
  have r : sum3 (freqAt L F k) = (1+0)*total L F := by
    apply mass_at; intro b hb
    exact pair_out ik jk P.ne (by intro e; simp [F,e] at hb)
  rw [p] at r; exact r

theorem Block.fork_pressure (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (z : Silent L i k) (u : Z) :
    2 ≤ absent L (pair i j) j u + absent L (cube i j k) j u := by
  have := P.all_omissions H u
  by_cases a : absent L (pair i j) j u = 1
  · by_cases e : absent L (cube i j k) j u = 0
    · obtain ⟨v,t,hv,ht,vt⟩ := other (o i)
      have high (w : Z) (hw : w ≠ o k) : 1 ≤ strip L i j k v u w := by
        have q := P.fork_plain Q H ik e v w
        have r := P.fork_plain Q H ik e t w
        rw [P.sibling_full Q H ik z v hv w] at q
        rw [P.sibling_full Q H ik z t ht w] at r
        have p := Q.strip_one H ik.symm P.ne.symm hw u
        rw [perm3 _ hv ht vt] at p
        have eq : strip L i j k t u w = strip L i j k v u w := by
          apply same; intro b hb
          rw [P.same_pair H ht a hb,P.same_pair H hv a hb]
        omega
      obtain ⟨w,x,hw,hx,wx⟩ := other (o k)
      have r := P.strip_one H ik Q.ne.symm hv u
      rw [perm3 _ hw hx wx] at r
      have := high w hw; have := high x hx; omega
    · omega
  · omega

/-- Two siblings cannot absorb an entire missing edge in their lower-rank
contributions. One needs two rank-three occurrences, unless there is an active
projection on a different support. -/
theorem Block.fork_cost (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (z : Silent L i k) : 2 ≤ count L i j k := by
  have a : Xij L i j ≠ 5 := by
    intro e
    exact Q.heavy ((Xij_symm L k j).trans (P.five e k ik.symm))
  have t := P.pair_missing
  have p := absent_sum L (cube i j k) j (fun _ => cube_second)
  have r := P.fork_pressure Q H ik z
  have := r 0; have := r 1; have := r 2; have := P.cap
  unfold sum3 at t p; unfold count; omega

end Ternary.Sora
