import Ternary.VioletLink

/-! Reading an incoming label in every minimum section on the second axis. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t b c i j : I} {u v : Letter} {p : Tint}

inductive Place (L : List (Box 6)) (s : I) (u : Letter) (t : I) : Tint → Prop
  | hub {a b i j : I} : Frame L s u a b t i j → Place L s u t .hub
  | side {b c i j : I} : Frame L s u t b c i j → Place L s u t (.side b c)
  | main {a b c j : I} : Frame L s u a b c t j → Place L s u t (.main j)

theorem Place.link (d : Place L s u t p) (h : Double L) : Link L s u t p := by
  cases d with
  | hub x => exact x.hub h
  | side x => exact x.side h
  | main x => exact x.main h

theorem reverse (h : Double L) (r : Minimum L s u) (ne : s ≠ t) (g : Link L t v s p) :
    Place L s u t p := by
  obtain ⟨a,b,c,i,j,w⟩ := frame_of_minimum h r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := w.sep
  rcases all t with e|e|e|e|e|e
  · exact False.elim (ne e.symm)
  · subst t; rw [g.align (w.side h)]; exact .side w
  · subst t; rw [g.align (w.ab.side h)]; exact .side w.ab
  · subst t; rw [g.align (w.hub h)]; exact .hub w
  · subst t; rw [g.align (w.main h)]; exact .main w
  · subst t; rw [g.align (w.ij.main h)]; exact .main w.ij

/-- An incoming link determines the position in any chosen frame. -/
theorem locate {a : I} (h : Double L) (w : Frame L s u a b c i j)
    (ne : s ≠ t) (g : Link L t v s p) :
    (t=a ∧ p=.side b c) ∨ (t=b ∧ p=.side a c) ∨ (t=c ∧ p=.hub) ∨
    (t=i ∧ p=.main j) ∨ (t=j ∧ p=.main i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := w.sep
  rcases all t with e|e|e|e|e|e
  · exact False.elim (ne e.symm)
  · subst t; exact .inl ⟨rfl,g.align (w.side h)⟩
  · subst t; exact .inr (.inl ⟨rfl,g.align (w.ab.side h)⟩)
  · subst t; exact .inr (.inr (.inl ⟨rfl,g.align (w.hub h)⟩))
  · subst t; exact .inr (.inr (.inr (.inl ⟨rfl,g.align (w.main h)⟩)))
  · subst t; exact .inr (.inr (.inr (.inr ⟨rfl,g.align (w.ij.main h)⟩)))

end Ternary.Violet
