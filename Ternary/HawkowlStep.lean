import Ternary.CoalcrestAdjoint

/-! Local dependence on the one-instruction graph. -/
namespace Ternary.Hawkowl
open Lower Chart
set_option maxHeartbeats 3760000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
def Step : {n : Nat} → Window n → Window n → Window n → Prop
  | 0,_,_,_ => False
  | _+1,(t,q),(a,x),(b,y) =>
    (∃ i, t=some i ∧ b=perm i a ∧ y=x) ∨ (b=a ∧ Step q x y)

theorem reverse {y : Window d} (h : Step q x y) : Step q y x := by
  induction d with
  | zero => exact False.elim h
  | succ d ih =>
    obtain ⟨t,q⟩ := q
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rw [Step] at h ⊢
    rcases h with ⟨i,rfl,rfl,rfl⟩|⟨rfl,h⟩
    · exact .inl ⟨i,rfl,(invol i a).symm,rfl⟩
    exact .inr ⟨rfl,ih h⟩

theorem depends (f g : Window d → Int)
    (h : ∀ y, Step q x y → f y=g y) : run q f x=run q g x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨t,p⟩ := q
    obtain ⟨a,x⟩ := x
    have r : run p (fun y => f (a,y)) x=run p (fun y => g (a,y)) x :=
      ih _ _ (fun y z => h (a,y) (.inr ⟨rfl,z⟩))
    cases t with
    | none => exact r
    | some i =>
      rw [run,run,r,h (perm i a,x) (.inl ⟨i,rfl,rfl,rfl⟩)]

end Ternary.Hawkowl
