import Ternary.FlareAccount

namespace Ternary.Flare
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 1500000
variable {d : Nat} {A S M : List (Box (d+3))} {u v w : Axis d}

def solution (A S M : List (Box (d+3))) (u v w : Axis d) :=
  wide A u ∧ wide A v ∧ wide A w ∧
    ∀ x, sheet A u v w (tailVol x) (residue u v w S M x)

theorem initial (h : Mixed (A++S) M) (p : Pairs A) :
    solution A S M first second third := by
  refine ⟨fun b t => (p b t).1,fun b t => (p b t).2.1,fun b t => (p b t).2.2,?_⟩
  intro x i j k
  change (tr A x i j k + (tr S x i j k + 2*tr M x i j k)) % 4 = 2
  have e (t : Point d) : tally A (i,j,k,t) + (tally S (i,j,k,t) + 2*tally M (i,j,k,t)) = 2 := by
    rw [←Nat.add_assoc,←Cycle.count_join A S (i,j,k,t)];exact h _
  rw [projectedTrace,projectedTrace,projectedTrace,←mass_mul,←mass_add,←mass_add,
    funext e,mass_two]

theorem rotate (h : solution A S M u v w) : solution A S M v w u := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  intro x i j k
  have e (B : List (Box (d+3))) :
      arr B v w u (tailVol x) i j k = arr B u v w (tailVol x) k i j := by
    unfold arr;apply congrArg (total B);funext b;ac_rfl
  unfold residue
  rw [e,e,e];exact h.2.2.2 x k i j

def best (S M : List (Box (d+3))) (x : Window d) :=
  min (price2 (residue first second third S M x))
    (min (price2 (residue second third first S M x)) (price2 (residue third first second S M x)))

def pooled (S M : List (Box (d+3))) := census 1 1 (best S M)

theorem spot (h : solution A S M u v w) (x : Window d) :
    18 ≤ 2*marked A (tailVol x) + price2 (residue u v w S M x) :=
  localPrice h.1 h.2.1 h.2.2.1 (h.2.2.2 x)

theorem adaptive (h : Mixed (A++S) M) (p : Pairs A) :
    18*4^d ≤ 2*(2^d*A.length) + pooled S M := by
  have t (x : Window d) : 18 ≤ 2*marked A (tailVol x) + best S M x := by
    have g := initial h p
    have := spot g x;have := spot (rotate g) x;have := spot (rotate (rotate g)) x
    unfold best;omega
  have a := census_mono 1 1 t
  rw [census_add,census_mul,marksTotal,census_const] at a
  exact a

theorem shopping (h : Mixed (A++S) M) (p : Pairs A) {g : Nat}
    (e : (A++S).length + M.length + g = 2^(d+3)) :
    2*(2^d*(S.length+M.length+2^d+g)) ≤ pooled S M := by
  have a := adaptive h p
  rw [List.length_append,Nat.pow_add] at e
  have b := congrArg (fun y => 2^d*y) e
  simp only [Nat.mul_add] at b
  rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow]] at a
  simp only [Nat.mul_add]
  rw [Nat.mul_comm _ (2^3),Nat.mul_left_comm] at b
  omega

theorem invoice (h : solution A S M u v w) :
    36*2^d ≤ 4*A.length + taxes u v w S M := by
  have t (x : Window d) : 18 ≤ 2*marked A (tailVol x) + due u v w S M x := by
    have := spot h x
    have := normSum u v w S M x
    unfold price2 norm at *
    split at * <;> omega
  have a := census_mono 1 1 t
  rw [census_add,census_mul,marksTotal,census_const,show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  have b := totalCost u v w S M
  grind

theorem shoppingAxes (h : Mixed (A++S) M) (p : Pairs A) :
    36*2^d ≤ 4*A.length + min (taxes first second third S M)
        (min (taxes second third first S M) (taxes third first second S M)) := by
  have z := initial h p
  have := invoice z;have := invoice (rotate z);have := invoice (rotate (rotate z))
  omega

end Ternary.Flare
