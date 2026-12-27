import Ternary.LyrebirdGrow

/-! A point of the replaced occurrence gives the new signal. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def roof (x : Point d) : Window (d+1) := (none,Foot.Mixed.pointWindow x)

theorem point_eq (b : Box d) (x : Point d) :
    vol (Foot.Mixed.pointWindow x) b=hit b x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change b.1.hit x.1 * vol (Foot.Mixed.pointWindow x.2) b.2=b.1.hit x.1 * hit b.2 x.2
    rw [ih]

theorem head_toll (b : Box d) (v : Fin 3) (x : Point d) :
    toll 0 (roof x) (pad v b)=hit b x := by
  have y : overlap none (.omitOne v)=2 := (by decide : ∀ u, overlap none (.omitOne u)=2) v
  unfold toll
  change (if DawnMix.size (.omitOne v)=2 then
    overlap none (.omitOne v)*vol (Foot.Mixed.pointWindow x) b/2 else 0)=_
  rw [show DawnMix.size (.omitOne v)=2 from side_mass _,ite_eq_left rfl,y,point_eq]
  omega

theorem head_hot {b : Box d} (p : FlareCut.Balanced (b::A)) : Signal (grow b A) 0 := by
  obtain ⟨x,hx,_⟩ := Goldcrest.meet_self b
  refine ⟨roof x,rfl,?_,?_⟩
  · have q (a : Box d) (v : Fin 3) : oddHit (roof x) (pad v a)=0 := by
      have y : overlap none (.omitOne v)=2 := (by decide : ∀ u, overlap none (.omitOne u)=2) v
      change overlap none (.omitOne v)*vol (Foot.Mixed.pointWindow x) a%2=0
      rw [y];omega
    have g : Active.count (A.map (pad 0)) (roof x)=0 := by
      clear p
      unfold Active.count
      induction A with
      | nil => rfl
      | cons a A ih => rw [List.map_cons,total_cons,q,ih]
    unfold Active.count grow at *
    rw [total_cons,total_cons,q,q,g]
  have g : total (A.map (pad 0)) (toll 0 (roof x))=tally A x := by
    clear p
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.map_cons,total_cons,head_toll,ih,Goldcrest.tally_head]
  have := p x
  rw [Goldcrest.tally_head] at this
  unfold grow
  rw [total_cons,total_cons,g,head_toll,head_toll]
  omega

end Ternary.Lyrebird
