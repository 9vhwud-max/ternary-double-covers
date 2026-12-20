import Ternary.GateSixRows

/-! Components of size six are allowed to straddle the partition:
only the common part of one block and one component needs width five. -/
namespace Ternary.Active.Refine.Cascade.GateSix
open Lower Chart Block
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n}

theorem together (cov : Double L) (pos : 0 < n) (w : Six L) (loc : LocalBits L c) :
    69 * V L c manyOn ≤ 67 * N L c manyOn := by
  obtain ⟨pick,valid⟩ := Leak.plan_exists L c pos
  have st : Fixed L (fun x => manyOn (sig L c x)) :=
    fun _ _ p u => congrArg manyOn (sig_move loc p u)
  have two (x) (a : manyOn (sig L c x) ≠ 0) (_ : count L x = 0) : Relax.Two L x := by
    obtain ⟨ne,p,q⟩ := valid x a
    obtain ⟨i,e,o⟩ := (sig_off _ _ _ _).mp p
    obtain ⟨j,f,r⟩ := (sig_off _ _ _ _).mp q
    exact ⟨i,j,o,r,fun t => ne (e.symm.trans ((congrArg c t).trans f))⟩
  have := joint cov w st two
  unfold V N; omega

theorem seven (cov : Double L) (pos : 0 < n) (w : Six L) (loc : LocalBits L c)
    (part : Leak.PartWidth L c) (sz : ∀ k, size (rest c k) ≤ 7) :
    3706 * 2^d ≤ 3685 * L.length := by
  obtain ⟨k,cap⟩ := pivotal loc pos
  obtain ⟨v,b,p,q⟩ := volumes L c k
  have := Leak.piece_residual cov part loc k
  have := Leak.piece_solo cov part loc k
  have := idle_price cov c
  have := seven_price cov loc (sz k)
  have := together cov pos w loc
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

theorem blocks (cov : Double L) (pos : 0 < n) (w : Six L) (loc : LocalBits L c)
    (sz : ∀ k, size (rest c k) ≤ 5) :
    3706 * 2^d ≤ 3685 * L.length :=
  seven cov pos w loc (Leak.width_by_size L sz) (fun k => Nat.le_trans (sz k) (by decide))

end Ternary.Active.Refine.Cascade.GateSix
