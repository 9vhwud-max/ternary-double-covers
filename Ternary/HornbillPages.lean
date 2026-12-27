import Ternary.HoatzinBound

namespace Ternary.Hornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule

/-! A parity test for two partial lines meeting at a light point. -/

section
variable {p : Map2} {a b s t : Ink}

/-- A line of sum two with a specified one has one vacancy. -/
theorem other_one (g : Ink → Nat) (v : g x=1) (e : sum3 g=2) :
    ∃ a s, a≠x ∧ s≠x ∧ a≠s ∧ g a=0 ∧ g s=1 := by
  obtain ⟨a,b,ha,hb,ab⟩ := other_two x
  rw [shuffled g ha hb ab] at e
  by_cases z : g a=0
  · exact ⟨a,b,ha,hb,ab,z,by omega⟩
  exact ⟨b,a,hb,ha,Ne.symm ab,by omega,by omega⟩

theorem level (g : Ink → Nat) (h : ∀ i, 2*g i≤sum3 g)
    (v : g x=0) (ax : a≠x) (sx : s≠x) (as' : a≠s) : g a=g s := by
  have := h a; have := h s; have := shuffled g ax sx as'
  omega

/-- If two partial lines meet at a one, their common omission
multiplicity is even. The analogous corner at a zero has no such parity. -/
theorem gap_even (h : Frame p) (v : p x y=1) (r : horiz p x=2) (c : vert p y=2) :
    ∃ w, miss p x y=2*w := by
  obtain ⟨a,s,ax,sx,as',ay,sy⟩ := other_one (fun u => p u y) v c
  obtain ⟨b,t,by',ty,bt,xb,xt⟩ := other_one (p x) v r
  have e : p a b=p a t := level _ (h.hor a) ay by' ty bt
  have f : p a b=p s b := level (fun u => p u b) (fun u => h.ver u b) xb ax sx as'
  have areaEq : area p=horiz p x+horiz p a+horiz p s := shuffled _ ax sx as'
  have rowA : horiz p a=p a y+p a b+p a t := shuffled _ by' ty bt
  have rowS : horiz p s=p s y+p s b+p s t := shuffled _ by' ty bt
  have colT : vert p t=p x t+p a t+p s t := shuffled (fun u => p u t) ax sx as'
  have := h.hor s t; have := h.valid s t; have := h.even; have := h.valid x y
  exact ⟨p a b,by omega⟩

theorem control_pair (h : Frame p) (v : p x y=1) (r : horiz p x=3) (c : vert p y=3) :
    area p=8+2*miss p x y := by
  have := h.valid x y; have := h.even; omega

theorem match_parity {F : Map3} (h : Stack F) (v : ∀ z, F x y z=1)
    (r : horiz (pageZ F t) x=2) (c : vert (pageZ F t) y=2)
    (rs : horiz (pageZ F s) x=3) (cs : vert (pageZ F s) y=3)
    (ra : horiz (pageZ F a) x=3) (ca : vert (pageZ F a) y=3)
    (at' : a≠t) (st : s≠t) (as' : a≠s) (small : area (pageZ F s)≤8) :
    ∃ w, area (pageZ F a)=8+4*w := by
  obtain ⟨w,hw⟩ := gap_even (h.top t) (x:=x) (y:=y) (v t) r c
  have near := control_pair (h.top s) (x:=x) (y:=y) (v s) rs cs
  have far := control_pair (h.top a) (x:=x) (y:=y) (v a) ra ca
  have b := h.link x y t
  have d := h.link x y a
  rw [shuffled _ at' st as'] at b d
  exact ⟨w,by omega⟩
end

/-! Matched full pages cannot have areas eight and ten. -/

section
variable {s t a : Ink}

theorem page_lines (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hx : axis v i=some x) (hy : axis v j=some y) (L : List (Box d)) (t : Ink) :
    horiz (pageZ (half L v i j k) t) x=loadAt L (child v k t) j ∧
    vert (pageZ (half L v i j k) t) y=loadAt L (child v k t) i := by
  have ax : axis (child v k t) i=some x := by
    rw [child,axis_put_other _ _ _ _ ik.symm,hx]
  have ay : axis (child v k t) j=some y := by
    rw [child,axis_put_other _ _ _ _ jk.symm,hy]
  rw [slab_leaf,horiz_slab _ _ ij,at_letter ax,vert_slab,at_letter ay]
  exact ⟨rfl,rfl⟩

theorem across (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (g : loadAt L v k=3)
    (ei : loadAt L (child v k t) i=2) (ej : loadAt L (child v k t) j=2)
    (fi : ∀ z, z≠t → loadAt L (child v k z) i=3)
    (fj : ∀ z, z≠t → loadAt L (child v k z) j=3)
    (at' : a≠t) (st : s≠t) (as' : a≠s) (small : sizeAt L (child v k s) i j≤8) :
    ∃ w, sizeAt L (child v k a) i j=8+4*w := by
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨y,hy⟩ := h.letter j hj
  have q (z : Ink) : half L v i j k x y z=1 := by
    have az : axis (child v k z) i=some x := by
      rw [child,axis_put_other _ _ _ _ ik.symm,hx]
    have bz : axis (child v k z) j=some y := by
      rw [child,axis_put_other _ _ _ _ jk.symm,hy]
    change slab L (child v k z) i j x y=1
    rw [slab,at_letter bz,at_letter az,load_three h hk g]
  have e := page_lines ij ik jk hx hy L
  exact match_parity (h.real hi hj hk ij ik jk).stack q
    ((e t).1.trans ej) ((e t).2.trans ei)
    ((e s).1.trans (fj s st)) ((e s).2.trans (fi s st))
    ((e a).1.trans (fj a at')) ((e a).2.trans (fi a at'))
    at' st as' small

noncomputable def large (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  if 10<sizeAt L v i j then bad L v i j else 0

noncomputable def bothFees (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  Flamingo.arm L v k*(bad L v i j+large L v i j)

theorem large_le (L : List (Box d)) (v : Window d) (i j : Fin d) :
    large L v i j≤bad L v i j := by unfold large; split <;> omega

theorem paid (ij : i≠j) (g : loadAt L v k=3) (p : Swollen L v i j) :
    1≤bothFees L v i j k ∧ (10<sizeAt L v i j → bothFees L v i j k=2) := by
  have b : bad L v i j=1 := by rw [bad,ite_eq_right ij,on_true p]
  rw [bothFees,Flamingo.arm,ite_eq_left g,Nat.one_mul,b]
  refine ⟨Nat.le_add_right _ _,fun e => ?_⟩
  rw [large,ite_eq_left e,b]
end

end Ternary.Hornbill
