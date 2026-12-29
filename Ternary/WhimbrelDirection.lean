import Ternary.WhimbrelProjection

/-! Orient steps simultaneously for all the other boxes. -/
namespace Ternary.Whimbrel
open Lower Chart
set_option maxHeartbeats 3920000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem orient (e : Step (plan b c) x y) (m : Mark b c x) :
    Change b c x y ∨ Change b c y x := by
  induction d with
  | zero => exact False.elim e
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    rw [plan,Step] at e
    rw [Forktail.mark] at m
    rcases e with ⟨i,w,rfl,rfl⟩|⟨rfl,e⟩
    · rcases (flip_letter w m.1).2 with rfl|rfl
      · exact .inl (change_here w b c _)
      rw [show perm i (some i)=none by simp [perm]]
      exact .inr (change_here w b c _)
    exact (ih e m.2).imp (fun h => change_later h _ _ _) (fun h => change_later h _ _ _)

theorem Change.rev (v : Change b c x y) : Change c b x y := by
  obtain ⟨f,i,k,w⟩ := v
  exact ⟨f,i,(mode_rev ..).trans k,w⟩

theorem Change.agree (v : Change b c x y) (p : Facet b c a y) :
    Mark b a x ∨ Mark c a x := by
  obtain ⟨f,i,m,_,_,w⟩ := v
  have t := w b a p.2.1
  have u := w c a p.2.2
  exact (retain m t.1 u.1).imp t.2 u.2

end Ternary.Whimbrel
