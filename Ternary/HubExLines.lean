import Ternary.HubExTable

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

open scoped Classical

theorem atZero (x : Window 5) (h : K x ≠ 0) :
    (N x = 0 ∧ T x = 1) ∨ N x = 2 := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  revert h a b c d e; decide +kernel

theorem shift (i : Fin 5) (f : Window 5 → Nat) (x : Window 5) (u : Cut) :
    allAt i f (put x i u) = allAt i f x := by
  simp only [allAt,put_twice]

theorem starTable (f : F i x = 1) :
    T (put x i none) = 1 ∧ allAt i N x = 6 ∧
    (allAt i value x < 258 ↔ weakBit i x = 1) ∧
    (allAt i quoted x < 36 ↔ redBit i x = 1) ∧
    (redBit i x = 1 → weakBit i x = 1 ∧ allAt i T x = 12) := by
  simpa only [shift,weakBit,redBit] using (lines i x).1 (constant f none)

theorem askRow (f : F i x = 1) :
    ask L i x + 129 * N x = 258 := by
  have k : K x ≠ 0 := by rw [(cell i x f).1]; decide
  rcases atZero x k with ⟨z,u⟩|p
  · simp [ask,mass x k,z,degreeAt,u,activity,f]
  simp [ask,mass x k,p]

theorem askSum (f : F i x = 1) : allAt i (ask L i) x = 258 := by
  have h := (starTable f).2.1
  have := askRow (constant f none)
  have := askRow (constant f (some 0))
  have := askRow (constant f (some 1))
  have := askRow (constant f (some 2))
  simp only [allAt,sum4,sum3] at h ⊢; omega

theorem sendSum (f : F i x = 1) : allAt i (send L i) x = allAt i value x := by
  have p (u : Cut) : send L i (put x i u) = value (put x i u) := by
    have k : K (put x i u) ≠ 0 := by rw [inK f]; decide
    have p := (binary _).2 k
    simp [send,surplusMark,value,mass _ k,degreeAt,activity,constant f,
      Nat.sub_eq_zero_of_le p.1]
  simp only [allAt,p]

theorem quotes (f : F i x = 1) : allAt i (quoteAt L) x = allAt i quoted x := by
  have p (u : Cut) : quoteAt L (put x i u) = quoted (put x i u) := by
    have k : K (put x i u) ≠ 0 := by rw [inK f]; decide
    simp only [quoteAt,quoted,mass _ k,degreeAt]
  simp only [allAt,p]

theorem weakIff (i : Fin 5) (x : Window 5) : OnWeak L i x ↔ weakBit i x = 1 := by
  constructor
  · intro w
    have f := (fieldBit i x).symm.trans (active w).1.1
    obtain ⟨u,h⟩ := w
    have p := h.2.2
    rw [shift,shift,askSum f,sendSum f] at p
    exact (starTable f).2.2.1.mp p
  intro w
  have f : F i x = 1 := by
    apply Classical.byContradiction; intro a
    have : F i (put x i none) ≠ 1 := by rwa [←fieldBit,field_self,fieldBit]
    have z := ((lines i x).2.1 this).1
    unfold weakBit at w
    omega
  refine ⟨none,keep (live f) none,star f,?_⟩
  rw [shift,shift,sendSum f,askSum f]
  exact (starTable f).2.2.1.mpr w

theorem redIff (i : Fin 5) (x : Window 5) : Red L i x ↔ redBit i x = 1 := by
  constructor
  · intro r
    have f := (fieldBit i x).symm.trans (active r.1).1.1
    exact (starTable f).2.2.2.1.mp (by rw [←quotes f]; exact r.2)
  intro r
  have f : F i x = 1 := by
    apply Classical.byContradiction; intro a
    have : F i (put x i none) ≠ 1 := by rwa [←fieldBit,field_self,fieldBit]
    have z := ((lines i x).2.1 this).2
    unfold redBit at r
    omega
  obtain ⟨_,_,_,a,b⟩ := starTable f
  exact ⟨(weakIff i x).mpr (b r).1,by rw [quotes f]; exact a.mpr r⟩

end Ternary.Active.Refine.Foot.Offset.HubEx
