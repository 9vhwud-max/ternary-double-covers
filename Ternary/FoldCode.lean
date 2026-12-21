import Ternary.FoldOdd
import Ternary.FoldBits

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

private theorem freeI (r) : Span.mask (colour5 x b c f) t r = true ↔
    Ink x b c t (f r) 1 ∧ Ink x b c t (f r) 2 := by
  unfold Span.mask colour5;split <;> (try split) <;> simp_all

private theorem accepts (r) {l : Fin 3} (p : l=1 ∨ l=2)
    (m : Ink x b c t (f r) l) : Span.match1 (colour5 x b c f t r) l = 1 := by
  rcases p with rfl|rfl <;> unfold Span.match1 colour5 <;> split <;> (try split) <;> simp_all

private theorem usable (h : Peak L x b c) (w : Wheel L x b f)
    (nos : ¬Spans L x b c (rot f r)) (mt : t ∈ L) (e : PassAt x b c t (rot f r) v) :
    Span.ok (Span.mask (colour5 x b c f) t) r = true := by
  let m := Span.mask (colour5 x b c f) t
  have outer (i : Fin 5) (z : CrossBit x b c t (rot f r i)) : m (r+i) = false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have y := (freeI _).mp a
    unfold CrossBit rot at z;grind
  have no : ¬ (m r = true ∧ m (r+1) = true ∧ m (r+3) = true) := by
    intro g
    apply nos
    apply recovered h (w.spin r) mt e.1
    intro i k
    apply (switch_test h ((w.spin r).gold i) t).1.mp
    apply (freeI (f:=f) (r+i)).mp
    change m (r+i) = true
    rcases k with rfl|rfl|rfl
    · rw [(by decide +kernel : ∀ u : Fin 5, u+0=u) r];exact g.1
    · exact g.2.1
    exact g.2.2
  change Span.ok m r = true
  simp [Span.ok,outer 2 e.1.2.1,outer 4 e.1.2.2]
  grind


private theorem colourOk (n : NewBox x b c t f) (r : Fin 5) (u : Fin 3)
    (v : u=1 ∨ u=2) (h : Span.match1 (colour5 x b c f t r) u = 1) :
    Ink x b c t (f r) u := by
  have := n.2.1 r
  rcases v with rfl|rfl <;> unfold Span.match1 colour5 at h <;>
    split at h <;> (try split at h) <;> simp_all

private theorem crossOk (n : NewBox x b c t f) (r : Fin 5)
    (m : Span.mask (colour5 x b c f) t r = false) : CrossBit x b c t (f r) := by
  have := n.2.1 r
  have a := freeI (x:=x) (b:=b) (c:=c) (f:=f) (t:=t) r
  unfold CrossBit;grind

theorem decodeHit (h : Peak L x b c) (w : Wheel L x b f)
    (no : ¬Spans L x b c (rot f r)) (mt : t ∈ L) (n : NewBox x b c t f)
    {i j k : Fin 3} (hi : i=1 ∨ i=2) (hj : j=1 ∨ j=2) (hk : k=1 ∨ k=2) :
    Span.hit (colour5 x b c f) r i j k t =
      flag (PassAt x b c t (rot f r) (row5 i j 1 k 1)) := by
  have rw0 : r+0=r := (by decide +kernel : ∀ u : Fin 5, u+0=u) r
  have back : Span.hit (colour5 x b c f) r i j k t ≠ 0 →
      PassAt x b c t (rot f r) (row5 i j 1 k 1) := by
    intro y;unfold Span.hit at y;split at y <;> try contradiction
    rename_i ok
    simp only [Span.ok,Bool.not_eq_true',Bool.or_eq_false_iff] at ok
    have cv (a b c : Nat) (u : a*b*c≠0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
      simp only [ne_eq,Nat.mul_eq_zero,not_or] at *;exact ⟨u.1.1,u.1.2,u.2⟩
    have z := cv _ _ _ y
    have small (a b) : Span.match1 a b ≠ 0 → Span.match1 a b = 1 := by
      unfold Span.match1;split <;> simp
    refine ⟨⟨fun j a => n.1 _ (fun u e => ?_),crossOk n _ ok.1.1,crossOk n _ ok.1.2⟩,?_⟩
    · apply a (u-r);unfold rot
      rwa [show r+(u-r)=u from (by decide +kernel : ∀ a b : Fin 5, a+(b-a)=b) r u]
    intro m hm
    rcases hm with rfl|rfl|rfl
    · unfold rot;rw [rw0];exact colourOk n _ _ hi (small _ _ z.1)
    · exact colourOk n _ _ hj (small _ _ z.2.1)
    exact colourOk n _ _ hk (small _ _ z.2.2)
  by_cases p : PassAt x b c t (rot f r) (row5 i j 1 k 1)
  · have a : Ink x b c t (f (r+0)) i := p.2 0 (.inl rfl)
    rw [rw0] at a
    have l : Ink x b c t (f (r+1)) j := p.2 1 (.inr (.inl rfl))
    have m : Ink x b c t (f (r+3)) k := p.2 3 (.inr (.inr rfl))
    simp only [Span.hit,usable h w no mt p,ite_true,accepts _ hi a,accepts _ hj l,
      accepts _ hk m,Nat.one_mul,flagged p]
  have := Classical.byContradiction (fun e => p (back e))
  simp [flag,p,this]

/-- Equality for the actual multiset, before parity cancellation. -/
theorem jointOdd (h : Peak L x b c) (w : Wheel L x b f)
    (no : ∀ r, ¬Spans L x b c (rot f r)) :
    Span.Odd (secondaries L x b c f) (colour5 x b c f) := by
  intro r i j k hi hj hk
  have hv : Binary (row5 i j 1 k 1) := by
    intro z;rcases fiveCases z with rfl|rfl|rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact .inl rfl
    · exact hk
    exact .inl rfl
  have odd := oddFace h w (no r) hv
  rw [foldSum _ (b:=fun t => flag (PassAt x b c t (rot f r) (row5 i j 1 k 1)))
    (fun _ m => decodeHit h w (no r) (inSecond.mp m).1 (inSecond.mp m).2 hi hj hk)]
  exact odd

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
