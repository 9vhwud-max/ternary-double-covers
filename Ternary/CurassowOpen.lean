import Ternary.CurassowExact

/-! If all coordinates are closed the common support fits a single mark rectangle. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

/-- No side has both its marked cuts covering all support at this coordinate. -/
def OpenAxis (f : Signal d) (j : Fin d) :=
  ∀ s : Side, ∃ w, f w=1 ∧ shows (axis w j) s=0

theorem open_lift {f : Signal (d+1)} {u : Cut}
    (h : OpenAxis (cut f u) j) : OpenAxis f j.succ := by
  intro s
  obtain ⟨w,y,k⟩ := h s
  exact ⟨(u,w),y,k⟩

theorem closed_axis {f : Signal d} (h : ¬OpenAxis f j) :
    ∃ s : Side, ∀ w, f w=1 → shows (axis w j) s=1 := by
  apply Classical.byContradiction;intro no
  apply h;intro s
  apply Classical.byContradiction;intro e
  refine no ⟨s,fun w t => ?_⟩
  exact (admits_bit (axis w j) (some s)).resolve_left (fun x => e ⟨w,t,x⟩)

theorem make_mask {α : Type} (f : α → Signal d)
    (h : ∀ i : Fin d, ∃ s : Side, ∀ a w, f a w=1 → shows (axis w i) s=1) :
    ∃ b : Box d, ∀ a w, f a w=1 → mark w b=1 := by
  induction d generalizing α with
  | zero => exact ⟨(),fun _ _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨s,p⟩ := h 0
    let g := fun x : α × Cut => cut (f x.1) x.2
    have b (i : Fin d) : ∃ t : Side, ∀ x w, g x w=1 → shows (axis w i) t=1 := by
      obtain ⟨t,m⟩ := h i.succ
      exact ⟨t,fun x w y => m x.1 (x.2,w) y⟩
    obtain ⟨c,k⟩ := ih g b
    refine ⟨(s,c),fun a w y => ?_⟩
    obtain ⟨u,w⟩ := w
    have v : shows u s=1 := p a (u,w) y
    have z := k (a,u) w y
    have t : mark (d:=d+1) (u,w) (s,c)=shows u s*mark w c := peel (s,c) u w
    exact t.trans (by rw [v,z])

end Ternary.Curassow
