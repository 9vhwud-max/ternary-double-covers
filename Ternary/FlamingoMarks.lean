import Ternary.FlamingoCross

namespace Ternary.Flamingo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider

/-! Two ordinary punctured pages forbid hidden double omissions. -/

section
/-- Through a full line with a punctured transverse plane, the hole
removes exactly one parallel full line. -/
theorem vacancy_lines (h : Cell L J v) (hi : i∈J) (hk : k∈J) (ik : i≠k)
    (a : loadAt L v i=3) (b : loadAt L v k=3) (e : sizeAt L v i k≤8)
    {t : Ink} (g : Gap L v i k t) :
    loadAt L (child v k t) i=2 ∧ ∀ z, z≠t → loadAt L (child v k z) i=3 := by
  obtain ⟨p,s⟩ := full_cell h hi hk ik a b e
  obtain ⟨_,w,hw⟩ := g
  have ht : slab L v i k w t=0 := by simp [slab,halfAt,hw]
  have h2 := (p.near s w t).2.1
  have h1 : vert (slab L v i k) t ≤ slab L v i k w t+2*1 :=
    upper3 _ (fun u => p.bit u t) w
  rw [ht,vert_slab] at h1
  rw [vert_slab] at h2
  exact ⟨by omega,p.another s ht⟩

/-- All parallel pages are light: the two punctured pages exclude a double
omission on the last page by the common-list identity. -/
theorem center_book {F : Map3} {t : Ink} (h : Stack F) (q : ∀ u, F x y u=1)
    (a : horiz (pageZ F t) x=2) (b : vert (pageZ F t) y=2)
    (e : ∀ u, u≠t → horiz (pageZ F u) x=3 ∧ vert (pageZ F u) y=3 ∧
      area (pageZ F u)≤8) : Book F := by
  have z (u : Ink) (ne : u≠t) : miss (pageZ F u) x y=0 ∧ Plane (pageZ F u) := by
    obtain ⟨r,c,m⟩ := e u ne
    obtain ⟨p,w⟩ := full_pattern (h.top u) x y r c m
    have d := p.valid x y
    have f : pageZ F u x y=1 := q u
    have := p.even
    exact ⟨by omega,p⟩
  have m : mass2 (pageZ F t)=2 := by
    obtain ⟨u,w,hu,hw,huw⟩ := other_two t
    have d := h.link x y t
    rw [shuffled _ hu hw huw,(z u hu).1,(z w hw).1] at d
    have := (h.top t).valid x y
    have : pageZ F t x y=1 := q t
    omega
  apply h.book
  intro i j u
  by_cases r : u=t
  · subst u
    have d : 2*F i j t ≤ mass2 (pageZ F t) := (h.top t).bound i j
    omega
  exact (z u r).2.bit i j

theorem slab_leaf (L : List (Box d)) (v : Window d) (i j k : Fin d) (t : Ink) :
    pageZ (half L v i j k) t=slab L (child v k t) i j := rfl

theorem center_frame (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (hx : axis v i=some x) (hy : axis v j=some y)
    {t : Ink} (g : loadAt L v k=3) (a : loadAt L (child v k t) i=2)
    (b : loadAt L (child v k t) j=2)
    (e : ∀ u, u≠t → loadAt L (child v k u) i=3 ∧ loadAt L (child v k u) j=3 ∧
      sizeAt L (child v k u) i j≤8) : Book (half L v i j k) := by
  have r (u : Ink) : axis (child v k u) i=some x := by
    rw [child,axis_put_other _ _ _ _ ik.symm,hx]
  have s (u : Ink) : axis (child v k u) j=some y := by
    rw [child,axis_put_other _ _ _ _ jk.symm,hy]
  have q (u : Ink) : half L v i j k x y u=1 := by
    change slab L (child v k u) i j x y=1
    rw [slab,at_letter (s u),at_letter (r u),load_three h hk g]
  apply center_book (t:=t) (h.real hi hj hk ij ik jk).stack q
  · rw [slab_leaf,horiz_slab _ _ ij,at_letter (r t),b]
  · rw [slab_leaf,vert_slab,at_letter (s t),a]
  intro u ne
  obtain ⟨eu,fu,su⟩ := e u ne
  rw [slab_leaf,horiz_slab _ _ ij,vert_slab,at_letter (r u),at_letter (s u)]
  exact ⟨fu,eu,su⟩
end

/-! Directions, costs and an intermediate pivot for the transfer. -/

section
open scoped Classical

noncomputable def unitCost (p : Prop) : Nat := if p then 1 else 0

theorem on_true {p : Prop} (e : p) : unitCost p=1 := ite_eq_left e
theorem on_false {p : Prop} (e : ¬p) : unitCost p=0 := ite_eq_right e
theorem on_bound (p : Prop) : unitCost p≤1 := by unfold unitCost; split <;> decide

def arm (L : List (Box d)) (v : Window d) (i : Fin d) :=
  if loadAt L v i=3 then 1 else 0

def rim (L : List (Box d)) (v : Window d) (i : Fin d) :=
  if halfAt L v=0 ∧ loadAt L v i=2 then 1 else 0

/-- Condition for a good pair of light full lines. -/
def Slender (L : List (Box d)) (v : Window d) (i k : Fin d) :=
  loadAt L v i=3 ∧ loadAt L v k=3 ∧ sizeAt L v i k≤8

def Swollen (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  loadAt L v i=3 ∧ loadAt L v j=3 ∧ 8<sizeAt L v i j

def Matched (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  Slender L v i k ∧ Slender L v j k ∧ colour L v i k=colour L v j k

def Target (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  halfAt L v=0 ∧ loadAt L v i=2 ∧ Opens L v j k

def Pivot (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  halfAt L v=1 ∧ (∃ a, Target L (child v i a) i j k) ∧
  ∀ z, some z≠axis v k → loadAt L (child v k z) j=3 ∧ sizeAt L (child v k z) i j≤8

theorem arm_bound (L : List (Box d)) (v : Window d) (i : Fin d) : arm L v i≤1 :=
  by unfold arm; split <;> decide

theorem rim_bound (L : List (Box d)) (v : Window d) (i : Fin d) : rim L v i≤1 :=
  by unfold rim; split <;> decide

theorem door_bound (L : List (Box d)) (v : Window d) (j k : Fin d) :
    door L v j k≤1 := by unfold door; split <;> decide

theorem ticket (L : List (Box d)) (v : Window d) (i j k : Fin d) :
    unitCost (Target L v i j k)=rim L v i * door L v j k := by
  by_cases e : halfAt L v=0 ∧ loadAt L v i=2
  · simp [unitCost,Target,rim,door,e.1,e.2]
  simp only [rim,ite_eq_right e,Nat.zero_mul]
  exact on_false (fun p => e ⟨p.1,p.2.1⟩)

theorem open_at (h : Opens L v j k) (z : Ink) (e : some z≠axis v k) :
    loadAt L (child v k z) j=3 := by
  simp [loadAt,lineSum,sum3,h.2 z e]
end

end Ternary.Flamingo
