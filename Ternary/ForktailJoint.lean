import Ternary.ForktailAxes

/-! A one-step constraint on all possible third boxes. -/
namespace Ternary.Forktail
open Lower Chart
set_option maxHeartbeats 3770000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Leads (b c : Box d) (x y : Window d) :=
  ∀ a, Mark b a y → Mark c a y → Mark b a x ∨ Mark c a x

theorem lift {s t : Side} {i : Fin 3} (m : mode s t=some i)
    (b c : Box d) (x : Window d) :
    Leads (d:=d+1) (s,b) (t,c) (none,x) (some i,x) := by
  rintro ⟨l,a⟩ f g
  rw [mark] at f g
  rw [mark,mark]
  rcases retain m f.1 g.1 with z|z
  · exact .inl ⟨z,f.2⟩
  exact .inr ⟨z,g.2⟩

theorem extend {y : Window d} (p : Leads b c x y) (s t : Side) (u : Cut) :
    Leads (d:=d+1) (s,b) (t,c) (u,x) (u,y) := by
  rintro ⟨l,a⟩ f g
  rw [mark] at f g
  rw [mark,mark]
  rcases p a f.2 g.2 with z|z
  · exact .inl ⟨f.1,z⟩
  exact .inr ⟨g.1,z⟩

theorem joint {y : Window d} (p : Step (plan b c) x y) (f : Mark b c x) :
    Mark b c y ∧ (Leads b c x y ∨ Leads b c y x) := by
  induction d with
  | zero => exact False.elim p
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    rw [plan,Step] at p
    rw [mark] at f ⊢
    rcases p with ⟨i,m,rfl,rfl⟩|⟨rfl,p⟩
    · obtain ⟨a,rfl|rfl⟩ := flip_letter m f.1
      · exact ⟨⟨a,f.2⟩,.inl (lift m _ _ _)⟩
      rw [show perm i (some i)=none by simp [perm]] at a ⊢
      exact ⟨⟨a,f.2⟩,.inr (lift m _ _ _)⟩
    obtain ⟨a,r⟩ := ih p f.2
    exact ⟨⟨f.1,a⟩,r.imp (fun z => extend z _ _ _) (fun z => extend z _ _ _)⟩

end Ternary.Forktail
