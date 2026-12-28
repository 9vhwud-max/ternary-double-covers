import Ternary.HillstarTables

/-! Mixed upper prices: a full mask rules out every full ordinary occurrence. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

/-- Two boxes of full pair rank have a common point. -/
theorem overlap_top (b c : Box d) (g : pairs b=d) (k : pairs c=d) :
    ∃ p, hit b p=1 ∧ hit c p=1 := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    have hb := pairs_le (d:=d) b.2
    have hc := pairs_le (d:=d) c.2
    have u (a : Box (d+1)) (e : pairs a=d+1) (t : pairs (d:=d) a.2 ≤ d) :
        isPair a.1=1 ∧ pairs (d:=d) a.2=d := by
      rw [pairs] at e
      cases w : a.1 with
      | one x =>
        rw [w] at e
        exact False.elim (Nat.not_lt_of_ge t (by rw [show pairs (d:=d) a.2 = d+1 from e]; omega))
      | omitOne x =>
        rw [w] at e
        exact ⟨rfl,Nat.succ.inj e⟩
    obtain ⟨bb,rt⟩ := u b g hb
    obtain ⟨cc,st⟩ := u c k hc
    have mask (s t : Side) (a : isPair s=1) (f : isPair t=1) :
        ∃ v, s.hit v=1 ∧ t.hit v=1 := by
      cases s <;> cases t <;> simp [isPair] at a f
      rename_i i j
      revert i j
      decide
    obtain ⟨v,y,z⟩ := mask b.1 c.1 bb cc
    obtain ⟨p,r,s⟩ := ih _ _ rt st
    exact ⟨(v,p),by change b.1.hit v * hit b.2 p = 1; rw [y,r],
      by change c.1.hit v * hit c.2 p = 1; rw [z,s]⟩

theorem separate (h : Mixed S M) (m : C M d≠0) : C S d=0 := by
  by_cases p : ∃ b ∈ M, pairs b=d
  · obtain ⟨b,t,u⟩ := p
    apply Sora.vanish
    intro c v
    split
    · next e =>
      obtain ⟨x,r,s⟩ := overlap_top b c u e
      have l : hit b x ≤ tally M x := Sora.term t (fun w => hit w x)
      have a : hit c x ≤ tally S x := Sora.term v (fun w => hit w x)
      have := h x
      omega
    · rfl
  · exact False.elim (m (Sora.vanish (fun b hb => ite_eq_right fun e => p ⟨b,hb,e⟩)))

theorem cap2 {A U : List (Box 2)} (h : Mixed A U) : C A 2 + 4*C U 2 ≤ 4 := by
  have z := mass2 h
  have y := twolayers h
  simp only [Nat.reduceAdd,Nat.reduceMul] at y
  have t := separate h
  omega

theorem cap3 {A U : List (Box 3)} (h : Mixed A U) : C A 3 + 6*C U 3 ≤ 6 := by
  have v := mix_hi h (fun B => C B 2) (fun B => 4*C B 2) 4 (fun _ _ h' => cap2 h')
  simp only [Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at v
  have t := separate h
  omega

end Ternary.Hillstar
