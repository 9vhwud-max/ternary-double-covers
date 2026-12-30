import Ternary.VioletcapMove

/-! Every clean match advances along just one requested axis. -/
namespace Ternary.Violetcap
open Lower Chart
set_option maxHeartbeats 5740000
set_option maxRecDepth 5746

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck

theorem forward (h : Double L) (u : Match L c i j k) (hf : Firm L [i,j,k] c) :
    ∃ z, Hop k c z ∧ (Signal L z i j k ∨ Signal L z j i k) := by
  obtain ⟨ij,ik,jk,hi,hj,hk,e⟩ := u
  have li := tick_live hi
  have lj := tick_live hj
  have lk := tick_live hk
  obtain ⟨x,hx⟩ := letter li
  obtain ⟨y,hy⟩ := letter lj
  obtain ⟨z,hz⟩ := letter lk
  have hp := bundle h ij ik jk hf
  obtain ⟨fi,fj,fk⟩ := full_base h ij ik jk hp hx hy hz li lj lk
  obtain ⟨t,a,b,ha,hb⟩ := gaps h ij ik jk hp hx hy hz fi fj fk e
  have ht : z≠t := by intro r; subst t; have := fi a; omega
  have hu : Hop k c (child c k t) := ⟨z,t,hz,ht,rfl⟩
  obtain ⟨_,hs,all,_⟩ := hp.rigid fi fj fk ha hb
  have gap (r : Ink) (hr : r≠t) : ∃ X Y, x≠X ∧ y≠Y ∧ half L c i j k X Y r=0 := by
    change ∃ X Y, x≠X ∧ y≠Y ∧ pageZ (half L c i j k) r X Y=0
    rw [all r hr]
    exact off_centre (hp.top z) hs fi fj
  refine ⟨_,hu,?_⟩
  obtain ⟨ra,rb,pa|pb⟩ := hp.pin fi fj fk ha hb
  · apply Or.inl
    apply move_pin h ij ik jk hf hk (a:=a) hx hy gap
    intro X r
    split
    · next e => subst r; exact ra X
    next ne => exact (congrFun (congrFun (all r ne) a) X).trans (pa X)
  apply Or.inr
  apply move_pin h (Ne.symm ij) jk ik (turn hf) hk (a:=b) hy hx
  · intro r hr
    obtain ⟨X,Y,ex,ey,g⟩ := gap r hr
    refine ⟨Y,X,ey,ex,?_⟩
    unfold half; rw [tile_turn ij]; exact g
  intro X r
  have sw : half L c j i k b X r=half L c i j k X b r := by
    unfold half; rw [tile_turn ij]
  rw [sw]; split
  · next e => subst r; exact rb X
  next ne => exact (congrFun (congrFun (all r ne) X) b).trans (pb X)

end Ternary.Violetcap
