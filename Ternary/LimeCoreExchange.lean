import Ternary.LimeCore

/-! Exact deletion of an isolated double subfamily using any disjoint
subpacking as masks and real pairwise intersections in the remainder. -/
namespace Ternary.LimeCore
open Lower Chart DawnMix CometCore HaloAxis KiteCore CometInd Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M B I R : List (Box d)}

private theorem step (b : Box d) (L : List (Box d)) :
    ∃ N : List (Box d), N.length=total L (adj b) ∧
      ∀ x, tally N x = hit b x * tally L x := by
  induction L with
  | nil => exact ⟨[],rfl,by simp [tally]⟩
  | cons c L ih =>
    obtain ⟨N,s,p⟩ := ih
    by_cases e : live b c
    · obtain ⟨a,m⟩ := meet e
      refine ⟨a::N,by simp [adj,e,s,Nat.add_comm],?_⟩
      intro x
      have k : hit a x = hit b x * hit c x := congrFun m.symm x
      have := p x
      simp [tally,k,Nat.mul_add] at this ⊢
      omega
    refine ⟨N,by simp [adj,e,s],?_⟩
    intro x
    have k : hit b x * hit c x = 0 := Classical.byContradiction fun z => e ⟨x,z⟩
    rw [p]
    simp [tally,Nat.mul_add,k]

theorem intersections (R : List (Box d)) :
    ∃ N : List (Box d), N.length=CometInd.edges R ∧
      ∀ x, 2*tally N x + tally R x = tally R x * tally R x := by
  induction R with
  | nil => exact ⟨[],rfl,by simp [tally]⟩
  | cons b L ih =>
    obtain ⟨N,s,p⟩ := ih
    obtain ⟨K,t,u⟩ := step b L
    refine ⟨K++N,by rw [List.length_append,s,t];rfl,?_⟩
    intro x
    have w : tally (b::L) x = hit b x + tally L x := by simp [tally]
    rw [Cycle.count_join,w,u]
    have := p x
    rcases hitBit b x with e|e <;> rw [e] <;> grind

theorem exchange (h : Mixed A M) (r : A.Perm (B++(I++R))) (iso : Twice (I++R))
    (pack : ∀ x, tally I x ≤ 1) :
    ∃ N : List (Box d), Mixed B N ∧ N.length=M.length+I.length+CometInd.edges R := by
  obtain ⟨K,t,u⟩ := intersections R
  refine ⟨M++I++K,?_,by rw [List.length_append,List.length_append,t]⟩
  intro x
  have z := h x
  have y := iso x
  rw [tallyPerm r,Cycle.count_join,Cycle.count_join] at z
  rw [Cycle.count_join] at y
  rw [Cycle.count_join,Cycle.count_join]
  have := pack x
  have w := u x
  rcases (show tally R x=0 ∨ tally R x=1 ∨ tally R x=2 by omega) with e|e|e <;>
    rw [e] at w <;> omega

theorem dropSmall {C : List (Box d)} (h : Mixed A M) (r : A.Perm (B++C))
    (iso : Twice C) (small : C.length ≤ 4) (p : 0 < C.length) :
    2 ≤ C.length ∧ ∃ N : List (Box d), Mixed B N ∧ N.length ≤ M.length+C.length ∧
      (C.length ≤ 3 → N.length < M.length+C.length) := by
  cases C with
  | nil => contradiction
  | cons b L =>
    have q : 0 < L.length := by
      apply Nat.pos_of_ne_zero;intro z
      obtain ⟨x,s⟩ := JadeDist.inside b
      have := iso x
      simp [tally,List.length_eq_zero_iff.mp z,s] at this
    have pack (x : Point d) : tally [b] x ≤ 1 := by
      simp [tally];have := hitBit b x;omega
    obtain ⟨N,t,w⟩ := exchange (I:=[b]) (R:=L) h r iso pack
    have a := cap L
    simp only [List.length_cons,List.length_nil] at small w ⊢
    refine ⟨by omega,N,t,?_⟩
    rcases (show L.length=1 ∨ L.length=2 ∨ L.length=3 by omega) with e|e|e <;>
      rw [e] at a <;> omega

end Ternary.LimeCore
