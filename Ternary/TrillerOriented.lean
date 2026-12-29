import Ternary.TrillerRise

/-! Choose the same direction for the two tests. -/
namespace Ternary.Triller
open Lower Chart
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem oriented {y : Window d} (p : Step (plan b c) x y) (f : Mark b c x) :
    Mark b c y ∧ (Rise b c x y ∨ Rise b c y x) := by
  induction d with
  | zero => exact False.elim p
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    rw [plan,Step] at p
    rw [Forktail.mark] at f ⊢
    rcases p with ⟨i,m,rfl,rfl⟩|⟨rfl,p⟩
    · obtain ⟨a,rfl|rfl⟩ := flip_letter m f.1
      · exact ⟨⟨a,f.2⟩,.inl (rise_head m _ _ _)⟩
      rw [show perm i (some i)=none by simp [perm]] at a ⊢
      exact ⟨⟨a,f.2⟩,.inr (rise_head m _ _ _)⟩
    obtain ⟨a,r⟩ := ih p f.2
    exact ⟨⟨f.1,a⟩,r.imp (fun z => rise_tail z _ _ _) (fun z => rise_tail z _ _ _)⟩

end Ternary.Triller
