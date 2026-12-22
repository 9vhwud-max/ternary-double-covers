import Ternary.NovaPoint

/-! For pointwise multiplicities zero or two and pair sides only,
each marked occurrence is paired with exactly one other occurrence. -/
namespace Ternary.NovaPoint
open Lower Chart CometCore HaloAxis KiteFace Beacon SupportCode CometInd Active
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2500000
variable {d : Nat} {A : List (Box d)}

private def fill : {d : Nat} → Window d → Point d
  | 0, _ => ()
  | _+1, x => (x.1.getD 0,fill x.2)

private theorem mark (x : Window d) (b : Box d)
    (a : ∀ i, ∃ v, axis b i = .omitOne v) : oddHit x b ≤ hit b (fill x) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨v,e⟩ : ∃ v, b.1 = .omitOne v := a 0
    have y := ih x.2 b.2 (fun i => a i.succ)
    unfold oddHit
    rw [vol,hit,fill]
    cases t : x.1 with
    | none =>
      have g : overlap none (.omitOne v)=2 := by clear e;revert v;decide
      rw [e,g];omega
    | some j =>
      change b.1.hit j * vol x.2 b.2 %2 ≤ b.1.hit j * hit b.2 (fill x.2)
      have g : b.1.hit j = 0 ∨ b.1.hit j = 1 := by cases b.1 <;> simp [Side.hit] <;> grind
      rcases g with g|g
      · simp [g]
      simp only [g,Nat.one_mul];exact y

theorem marks (h : Twice A) (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (x : Window d) : count A x = 0 ∨ count A x = 2 := by
  have z : count A x ≤ tally A (fill x) :=
    total_le A _ (fun b => hit b (fill x)) (fun b m => mark x b (fun i => a i b m))
  have q : count A x%2=0 := (totalMod _ _).trans (even h x)
  have := h (fill x);omega

private theorem sq (A : List (Box d)) (x : Window d) :
    2*duos A (fun b c => oddHit x b * oddHit x c) + count A x = count A x * count A x := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have e : count (b::A) x = oddHit x b + count A x := total_cons _ _ _
    have r : total A (fun c => oddHit x b * oddHit x c) = oddHit x b * count A x := total_scale _ _ _
    rw [duos,r,e]
    rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with t|t <;> rw [t] <;> grind

theorem joint (h : Twice A) (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    2*duos A jointSize = 2^d*A.length := by
  have e (x : Window d) : 2*duos A (fun b c => oddHit x b * oddHit x c) = count A x := by
    have u := sq A x
    rcases marks h a x with k|k <;> rw [k] at u <;> omega
  have q := congrArg (census 1 1) (funext e)
  rw [census_mul,CometInd.allPairs (fun x b c => oddHit x b * oddHit x c),census_count] at q
  exact q

end Ternary.NovaPoint
