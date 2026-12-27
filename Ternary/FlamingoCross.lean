import Ternary.EiderActual

namespace Ternary.Flamingo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider

/-! Parallel planes and their total incidence. -/

section
def slab (L : List (Box d)) (v : Window d) (i j : Fin d) : Map2 :=
  fun a b => halfAt L (child (child v j b) i a)

def sizeAt (L : List (Box d)) (v : Window d) (i j : Fin d) := area (slab L v i j)

theorem children (ij : i≠j) (a b : Ink) :
    child (child v i a) j b=child (child v j b) i a := put_comm _ _ _ _ _ ij

theorem child_same (v : Window d) (i : Fin d) (a b : Ink) :
    child (child v i a) i b=child v i b := by unfold child; rw [put_twice]

theorem at_letter (e : axis v i=some x) : child v i x=v := by
  rw [child,←e,put_back]

theorem steady (L : List (Box d)) (v : Window d) (i : Fin d) (a : Ink) :
    loadAt L (child v i a) i=loadAt L v i := by
  simp only [loadAt,lineSum,child_same]

theorem slab_symm (L : List (Box d)) (v : Window d) (ij : i≠j) :
    slab L v i j=fun a b => slab L v j i b a := by
  funext a b
  rw [slab,slab,children ij]

theorem size_comm (L : List (Box d)) (v : Window d) (ij : i≠j) :
    sizeAt L v i j=sizeAt L v j i := by
  rw [sizeAt,sizeAt,slab_symm L v ij,area_v (slab L v j i)]
  rfl

theorem size_step (L : List (Box d)) (v : Window d) (i j : Fin d) (b : Ink) :
    sizeAt L (child v j b) i j=sizeAt L v i j := by
  unfold sizeAt
  apply congrArg area
  funext x y; rw [slab,slab,child_same]

theorem size_other (L : List (Box d)) (v : Window d) (ij : i≠j) (a : Ink) :
    sizeAt L (child v i a) i j=sizeAt L v i j := by
  rw [size_comm _ _ ij,size_step,size_comm _ _ ij.symm]

theorem vert_slab (L : List (Box d)) (v : Window d) (i j : Fin d) (b : Ink) :
    vert (slab L v i j) b=loadAt L (child v j b) i := rfl

theorem horiz_slab (L : List (Box d)) (v : Window d) (ij : i≠j) (a : Ink) :
    horiz (slab L v i j) a=loadAt L (child v i a) j := by
  rw [slab_symm _ _ ij]
  rfl

theorem size_sum (L : List (Box d)) (v : Window d) (i j : Fin d) :
    sizeAt L v i j=sum3 (fun b => loadAt L (child v j b) i) :=
  area_v _

theorem cell_frame (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    Frame (slab L v i j) := by
  have sub : [i,j]⊆J := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> assumption
  have hp := (h.sublist sub).common
  have ji : j.val≠i.val := fun e => ij (Fin.ext e.symm)
  apply frame_of_words (l:=rows [i,j] v L) (u:=fun w => w i.val)
    (r:=fun w => w j.val) (w:=fun _ => 1)
  intro a b
  let t : Row := fun n => if n=i.val then a else b
  have ht : stamp [i,j] v t=child (child v j b) i a := by simp [stamp,t,ji]
  rw [slab,←twice h.exactCover,←ht,←frequency hp]
  unfold FiberPair.freq pairs2
  apply congrArg
  funext w
  by_cases u : w i.val=a <;> by_cases r : w j.val=b <;>
    simp [names,FiberPair.hitOn,t,ji,allow,u,r]
end

/-! Crossing full lines with area at most eight. -/

section
theorem one_three (f : Ink → Nat) (h : ∀ a, 2*f a ≤ sum3 f)
    (e : sum3 f=3) (a : Ink) : f a=1 := by
  have t (b : Ink) : f b≤1 := by have := h b; omega
  have := upper3 _ t a; have := t a; omega

variable {p : Map2}

theorem exact_row (h : Frame p) (e : horiz p x=3) (a : Ink) : p x a=1 :=
  one_three _ (h.hor x) e a

theorem exact_col (h : Frame p) (e : vert p y=3) (a : Ink) : p a y=1 :=
  one_three _ (fun b => h.ver b y) e a

theorem full_pattern (h : Frame p) (x y : Ink)
    (e : horiz p x=3) (f : vert p y=3) (s : area p≤8) :
    Plane p ∧ area p=8 := by
  have q (a : Ink) : 2≤horiz p a := by
    have := h.hor a y; rw [exact_col h f] at this; omega
  obtain ⟨a,b,ha,hb,hab⟩ := other_two x
  have w : area p=horiz p x+horiz p a+horiz p b := shuffled _ ha hb hab
  have := q a; have := q b; have := h.even
  have m (z : Ink) : horiz p z≤3 := by
    have hz : z=x ∨ z=a ∨ z=b :=
      (show ∀ x a b z : Ink, a≠x → b≠x → a≠b → z=x ∨ z=a ∨ z=b by decide)
        x a b z ha hb hab
    rcases hz with rfl|rfl|rfl <;> omega
  refine ⟨h.light ?_,by omega⟩
  intro u t; have := m u; have := h.hor u t; omega

theorem full_cell (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j)
    (a : loadAt L v i=3) (b : loadAt L v j=3) (e : sizeAt L v i j≤8) :
    Plane (slab L v i j) ∧ sizeAt L v i j=8 := by
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨y,hy⟩ := h.letter j hj
  exact full_pattern (cell_frame h hi hj ij) x y
    (by rw [horiz_slab _ _ ij,at_letter hx,b]) (by rw [vert_slab,at_letter hy,a]) e

theorem load_three (h : Cell L J v) (hi : i∈J)
    (e : loadAt L v i=3) (a : Ink) : halfAt L (child v i a)=1 := by
  have z := whole h.exactCover (show live L v i=1 by rw [h.parity hi,e])
  have q (b : Ink) : 1≤halfAt L (child v i b) := by
    have t := z b; rw [twice h.exactCover] at t; omega
  obtain ⟨b,c,hb,hc,hbc⟩ := other_two a
  rw [loadAt,lineSum,shuffled _ hb hc hbc] at e
  have := q a; have := q b; have := q c; omega

theorem q_point (h : Cell L J v) (hi : i∈J) (e : loadAt L v i=3) : halfAt L v=1 := by
  obtain ⟨x,hx⟩ := h.letter i hi
  have t := load_three h hi e x
  rwa [at_letter hx] at t

theorem cross_gap (h : Cell L J v) (hi : i∈J) (hk : k∈J) (ik : i≠k)
    (a : loadAt L v i=3) (b : loadAt L v k=3) (e : sizeAt L v i k≤8) :
    ∃ t, Gap L v i k t := by
  obtain ⟨p,s⟩ := full_cell h hi hk ik a b e
  obtain ⟨t,w,ht⟩ := p.vacant s
  change halfAt L (child (child v k t) i w)=0 at ht
  refine ⟨t,?_,w,by rw [twice h.exactCover,ht,Nat.mul_zero]⟩
  intro he; rw [at_letter he.symm,load_three h hi a w] at ht; contradiction
end

end Ternary.Flamingo
