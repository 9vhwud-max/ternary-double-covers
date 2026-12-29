import Ternary.ForktailJoint

/-! Every actually supported triangle has an active fixed star. -/
namespace Ternary.Forktail
open Lower Chart
set_option maxHeartbeats 3770000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Facet (b c a : Box d) (x : Window d) :=
  Mark b c x ∧ Mark b a x ∧ Mark c a x

def Triple (b c a : Box d) :=
  ∃ t, hit b t≠0 ∧ hit c t≠0 ∧ hit a t≠0

theorem tail {s t l : Side} (m : Meet s t l) (h : Triple b c a) :
    Triple (d:=d+1) (s,b) (t,c) (l,a) := by
  obtain ⟨j,i,k,r⟩ := m
  obtain ⟨x,f,g,p⟩ := h
  exact ⟨(j,x),Nat.mul_ne_zero i f,Nat.mul_ne_zero k g,Nat.mul_ne_zero r p⟩

theorem pinned (w : Facet b c a x) (t : ¬Triple b c a) :
    Pin (plan b c) (Facet b c a) := by
  induction d with
  | zero => exact False.elim (t ⟨(),Nat.one_ne_zero,Nat.one_ne_zero,Nat.one_ne_zero⟩)
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨r,c⟩ := c
    obtain ⟨z,a⟩ := a
    obtain ⟨u,x⟩ := x
    have e (v : Cut) (y : Window d) :
        Facet (d:=d+1) (s,b) (r,c) (z,a) (v,y) →
          (On s r v ∧ On s z v ∧ On r z v) ∧ Facet b c a y := by
      intro f
      simp only [Facet,mark] at f
      exact ⟨⟨f.1.1,f.2.1.1,f.2.2.1⟩,f.1.2,f.2.1.2,f.2.2.2⟩
    rw [plan,Pin]
    by_cases h : Meet s r z
    · exact .inr ⟨Facet b c a,ih (e u x w).2 (fun p => t (tail h p)),
        fun y k => (e y.1 y.2 k).2⟩
    have m (v y) (f : Facet (d:=d+1) (s,b) (r,c) (z,a) (v,y)) :=
      block h (e v y f).1.1 (e v y f).1.2.1 (e v y f).1.2.2
    refine .inl ⟨?_,fun y k => (m y.1 y.2 k).1⟩
    have := (m u x w).2
    cases l : mode s r with
    | none => contradiction
    | some i => exact ⟨i,rfl⟩

end Ternary.Forktail
