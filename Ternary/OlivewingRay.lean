import Ternary.OlivewingBridge

/-! Reaching a gap on a single pair of axes. -/
namespace Ternary.Olivewing
open Lower Chart
set_option maxHeartbeats 5880000
set_option maxRecDepth 5886

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen

/-- A source for a missing position. Only one two-axis plane must be firm. -/
structure Ray (L : List (Box d)) (v z : Window d) (i k : Fin d) : Prop where
  ik : i≠k
  ai : tick L v i=1
  ak : tick L v k=1
  step : Hop k v z
  firm : Firm L [i,k] v
  hole : ∃ a, countAt L (child z i a)=0

theorem make_ray (h : Double L) (ik : i≠k)
    (f : Firm L [i,k] v) (ai : tick L v i=1) (ak : tick L v k=1) :
    ∃ z, Ray L v z i k := by
  obtain ⟨u,w,_,g,t⟩ := puncture h ik f ai ak
  obtain ⟨a,ha⟩ := letter (tick_live ak)
  have nw : a≠w := fun e => g (by rw [ha,e])
  exact ⟨child v k w,ik,ai,ak,⟨a,w,ha,nw,rfl⟩,f,u,t⟩

theorem Ray.end_tick (p : Ray L v z i k) : tick L z k=1 := by
  obtain ⟨_,w,_,_,rfl⟩ := p.step
  exact hot_step p.ak w

theorem Ray.transverse (p : Ray L v z i k) : axis z i=axis v i :=
  p.step.outside _ (Ne.symm p.ik)

theorem Ray.end_letter (p : Ray L v z i k) : ∃ a, axis z i=some a :=
  by rw [p.transverse]; exact letter (tick_live p.ai)

theorem Ray.end_firm (p : Ray L v z i k) : Firm L [i,k] z := by
  obtain ⟨_,w,_,_,rfl⟩ := p.step
  exact change_base p.firm ((same _ _).update (i:=k) (by simp) _)

theorem Ray.missing (p : Ray L v z i k) (g : countAt L (child z i a)=0)
    (hb : b∈units L z) : omission (axis b i)=a := by
  have f := clean_pair (p.end_firm.1 i (by simp)) (by simp) (same _ _) hb
  apply Classical.byContradiction
  exact fun n => vacuum g (carry_letter hb f n)

end Ternary.Olivewing
