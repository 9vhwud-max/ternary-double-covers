import Ternary.LimeHueBase

/-! In a partial double cover, a pair with disjoint mark sets forces
a second missing edge. -/
namespace Ternary.LimeHue
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2300000
variable {d : Nat} {a b : Box d}

private def meetS (s t : Side) := ∃ j, s.hit j ≠ 0 ∧ t.hit j ≠ 0

private theorem common (a b : Box d)
    (u : ∀ i, meetS (axis a i) (axis b i)) : live a b := by
  induction d with
  | zero => exact ⟨(),by change (1:Nat)*1 ≠ 0;decide⟩
  | succ n ih =>
    obtain ⟨j,p,q⟩ : meetS a.1 b.1 := u 0
    obtain ⟨x,m⟩ := ih a.2 b.2 (fun i => u i.succ)
    refine ⟨(j,x),?_⟩
    unfold inter at *
    simp only [hit]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero p (fun z => m (by rw [z,Nat.zero_mul])))
      (Nat.mul_ne_zero q (fun z => m (by rw [z,Nat.mul_zero])))

private theorem needs {a b : Box (d+1)} (e : live a b) (i : Fin (d+1)) :
    meetS (axis a i) (axis b i) := by
  obtain ⟨x,p⟩ := e
  unfold inter at p
  rw [Kite.selectAt a x i,Kite.selectAt b x i] at p
  exact ⟨axis x i,fun z => p (by simp [z]),fun z => p (by simp [z])⟩

private theorem starHit (a : Box (d+1)) (i : Fin (d+1)) (g : flag i a=1) :
    ∃ x, oddHit (star i x) a = 1 := by
  obtain ⟨t,u⟩ := JadeDist.inside (shrink a i)
  have w := Foot.Mixed.point_count [shrink a i] t
  simp [count,tally,u] at w
  exact ⟨Foot.Mixed.pointWindow t,by rw [singleMark,g,Nat.one_mul];exact w⟩

theorem conflict (dis : ¬live a b) :
    ∃ x, 1 ≤ oddHit x a + oddHit x b ∧
      ∀ c, live a c → live b c → oddHit x c = 0 := by
  cases d with
  | zero => exact False.elim (dis (common a b (fun i => Fin.elim0 i)))
  | succ n =>
    obtain ⟨i,p⟩ : ∃ i, ¬meetS (axis a i) (axis b i) :=
      Classical.byContradiction fun z => dis (common a b
        (fun i => Classical.byContradiction fun q => z ⟨i,q⟩))
    have m (s t : Side) (g : ¬meetS s t) :
        (2-size s = 1 ∨ 2-size t = 1) ∧
        (∀ u, meetS s u → meetS t u → 2-size u=0) := by
      constructor
      · cases s <;> cases t <;> revert g <;>
          rename_i y z <;> revert y z <;> unfold meetS <;> decide
      intro u
      cases s <;> cases t <;> cases u <;>
        rename_i y z r <;> revert g <;> revert y z r <;> unfold meetS <;> decide
    obtain ⟨u,w⟩ := m _ _ p
    have r (x : Window n) (c : Box (n+1)) (g : live a c) (k : live b c) :
        oddHit (star i x) c = 0 := by
      rw [singleMark,HaloAxis.flag,w _ (needs g i) (needs k i),Nat.zero_mul]
    rcases u with u|u
    · obtain ⟨x,e⟩ := starHit a i u
      exact ⟨star i x,by omega,r x⟩
    obtain ⟨x,e⟩ := starHit b i u
    exact ⟨star i x,by omega,r x⟩

theorem twoMiss (R : List (Box d)) (h : Twice (a::b::R))
    (z : ∀ x, oddHit x a + oddHit x b ≤ 1) :
    2*CometInd.edges (a::b::R) + (a::b::R).length + 4 ≤
      (a::b::R).length*(a::b::R).length := by
  have dis : ¬live a b := by
    rintro ⟨t,w⟩
    unfold inter at w
    have k : count [a,b] (Foot.Mixed.pointWindow t) ≤ 1 := by simp [count,z]
    rw [Foot.Mixed.point_count] at k
    simp [tally] at k
    have := hitBit a t;have := hitBit b t
    rcases Nat.eq_zero_or_pos (hit a t) with e|e
    · exact w (by rw [e,Nat.zero_mul])
    exact w (by rw [show hit b t=0 by omega,Nat.mul_zero])
  obtain ⟨x,p,t⟩ := conflict dis
  have j := z x
  have g : count (a::b::R) x %2 = 0 := (totalMod _ _).trans (even h x)
  have u : 1 ≤ total R (oddHit x) := by
    simp only [count,total_cons] at g;omega
  have v (c : Box d) (_ : c ∈ R) : oddHit x c ≤ Kite.miss a c + Kite.miss b c := by
    unfold Kite.miss
    have l : oddHit x c ≤ 1 := by unfold oddHit;omega
    split
    · next e =>
      split
      · next k => rw [t c e k];decide
      omega
    split <;> omega
  have w := total_le R _ _ v
  rw [total_plus] at w
  have f (c : Box d) (l : Box d) : Kite.miss c l = Kite.miss l c := by
    unfold Kite.miss;rw [Kite.flip]
  have y := Kite.missing (a::b::R)
  have eb : Kite.miss a b = 1 := ite_eq_right dis
  have ea : Kite.miss b a = 1 := (f b a).trans eb
  have ta : total R (fun c => Kite.miss c a) = total R (Kite.miss a) := by
    apply congrArg (total R);funext c;exact f c a
  have tb : total R (fun c => Kite.miss c b) = total R (Kite.miss b) := by
    apply congrArg (total R);funext c;exact f c b
  simp only [total_cons,total_plus,ta,tb] at y
  omega

end Ternary.LimeHue
