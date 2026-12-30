import Ternary.SilvercapEnlarge

/-! A face need not have constant activation of the original template. -/
namespace Ternary.Silvercap
open Lower Chart
set_option maxHeartbeats 6000000
set_option maxRecDepth 6006

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird

variable {r : Frame d k}

def Reaches (r : Frame d k) (w : Window d) (e : Sheet d) :=
  ∃ x, Shadow e (plug r w x)

theorem outer_active (p : Within r e) (a : Reaches r w e) :
    Shadow (widen r e) w := by
  obtain ⟨x,v⟩ := a
  exact (shadow_fixed (wider_shape p) w x).mp (outer_shadow r v)

theorem wider_assignment (r : Frame d k) (h : Prescribed e A) :
    Prescribed (widen r e) A := fun b m => wider_side r (h b m)

theorem inherit_match (r : Frame d k) (a : Starchaser.Fit e A) :
    Starchaser.Fit (insideForm r e) (A.map (trim r)) := by
  intro b m
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
  exact inner_match r (a c u)

theorem enter (h : Prescribed e A) (g : Even A)
    (p : Reaches r w e → Within r e ∧ Ready (A.map (trim r))) :
    Transfer r w A := by
  by_cases l : Reaches r w e
  · obtain ⟨s,y⟩ := p l
    exact active (wider_shape s) (outer_active s l) (wider_assignment r h) g y
  exact inactive h g (fun x v => l ⟨x,v⟩)

end Ternary.Silvercap
