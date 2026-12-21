import Ternary.RingMarks

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {Y : Fin 3 → Window d} {u v : Box d} {a : Fin 3}

open scoped Classical
noncomputable def flag (p : Prop) := if p then 1 else 0

theorem flagged {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
theorem tiny (p : Prop) : flag p ≤ 1 := by unfold flag;split <;> decide

private theorem lash (h : Peak L x b c) (w : Wheel L x b f) (p : Bar x b c f Y)
    (m : Wing L x b c (rot f r) t) (n : Wing L x b c (rot f s) u)
    (ne : r ≠ s) (mt : t ∈ atPoint L (Y a)) (mu : u ∈ atPoint L (Y a))
    (ha : a=1 ∨ a=2) : 4 ≤ count L (Y a) := by
  obtain ⟨⟨e,q,_,a1⟩,⟨l,b2,_,a2⟩⟩ := p.seeds h w
  rcases ha with rfl|rfl
  · exact triple4 h.cov mt mu a1 (m.diff w n ne) (m.old h (w.spin r) _ _ q)
      (n.old h (w.spin s) _ _ q)
  exact triple4 h.cov mt mu a2 (m.diff w n ne) (m.old h (w.spin r) _ _ b2)
    (n.old h (w.spin s) _ _ b2)

noncomputable def onBar (L : List (Box d)) (Y : Fin 3 → Window d) :=
  flag (4 ≤ count L (Y 0)) + flag (4 ≤ count L (Y 1)) + flag (4 ≤ count L (Y 2))

theorem Bar.rate (h : Peak L x b c) (w : Wheel L x b f) (p : Bar x b c f Y) :
    let H := flag (Leak L x b c f)
    let A := flag (Clean L x b c (rot f 3))
    let B := flag (Clean L x b c (rot f 4))
    H ≤ onBar L Y ∧ 2*H + A + B ≤ onBar L Y + 1 := by
  let D := fun r => Clean L x b c (rot f r)
  have double (a : D 3) (b4 : D 4) :
      flag (4 ≤ count L (Y 1)) + flag (4 ≤ count L (Y 2)) = 2 := by
    obtain ⟨t,m,m1,m2⟩ := p.clean h w (.inl rfl) a
    obtain ⟨u,n,n1,n2⟩ := p.clean h w (.inr rfl) b4
    rw [flagged (lash h w p m n (by decide) m1 n1 (.inl rfl)),
      flagged (lash h w p m n (by decide) m2 n2 (.inr rfl))]
  change flag _ ≤ _ ∧ 2*flag _ + flag (D 3) + flag (D 4) ≤ _
  unfold onBar
  have h3 := tiny (D 3);have h4 := tiny (D 4)
  by_cases q : Leak L x b c f
  case neg =>
    rw [show flag (Leak L x b c f) = 0 from ite_eq_right q]
    by_cases p3 : D 3
    · by_cases p4 : D 4
      · have := double p3 p4;omega
      rw [show flag (D 4) = 0 from ite_eq_right p4];omega
    rw [show flag (D 3) = 0 from ite_eq_right p3];omega
  obtain ⟨i,t,hi,m,mt,v⟩ := p.leak h w q
  obtain ⟨⟨e,s,me,_⟩,⟨g,r,mg,_⟩⟩ := p.seeds h w
  have l := triple4 h.cov mt me mg (m.old h (w.spin i) _ _ s)
    (m.old h (w.spin i) _ _ r) (apart h.pair s r (w.sep (by decide)))
  rw [flagged l,flagged q]
  have one (a) (ha : a=3 ∨ a=4) (d : D a) :
      1 ≤ flag (4 ≤ count L (Y 1)) + flag (4 ≤ count L (Y 2)) := by
    obtain ⟨u,n,n1,n2⟩ := p.clean h w ha d
    have ne : i ≠ a := by omega
    rcases v with v|v
    · rw [flagged (lash h w p m n ne v n1 (.inl rfl))];omega
    rw [flagged (lash h w p m n ne v n2 (.inr rfl))];omega
  by_cases p3 : D 3
  · by_cases p4 : D 4
    · have := double p3 p4;omega
    have := one 3 (.inl rfl) p3
    rw [show flag (D 4) = 0 from ite_eq_right p4];omega
  rw [show flag (D 3) = 0 from ite_eq_right p3]
  by_cases p4 : D 4
  · have := one 4 (.inr rfl) p4;omega
  rw [show flag (D 4) = 0 from ite_eq_right p4];omega

theorem triage (h : Peak L x b c) (w : Wheel L x b f) :
    flag (WideAt L x b c f) ≤ flag (Leak L x b c f) + flag (Leak L x b c (rot f 3)) +
      flag (Clean L x b c f) := by
  have := tiny (WideAt L x b c f)
  by_cases q : Leak L x b c f
  · rw [flagged q];omega
  by_cases a : Leak L x b c (rot f 3)
  · rw [flagged a];omega
  by_cases u : WideAt L x b c f
  · rw [flagged (w.clean h u q a)];omega
  rw [show flag (WideAt L x b c f) = 0 from ite_eq_right u];omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
