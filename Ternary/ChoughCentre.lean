import Ternary.ChoughForce

/-! A repeated axis excludes the centre and activates the other side. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

theorem middle_perm (z : Six s a b t i j) : Six s t a b i j := by
  obtain ⟨sa,sb,st,si,sj,ab,ta,ai,aj,bt,bi,bj,ti,tj,ij,all⟩ := z
  refine ⟨st,sa,sb,si,sj,ta.symm,bt.symm,ti,tj,ab,ai,aj,bi,bj,ij,?_⟩
  intro l
  rcases all l with e|e|e|e|e|e <;> simp [e]

/-- A doubled direction cannot see a marked centre at size 78. -/
theorem hub (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (f : Frame L s u a b t i j) : ¬Ready L t := by
  intro r
  obtain ⟨v,l⟩ := r
  have z := middle_perm f.sep
  have large := rim_large h n z.1
    (Violet.reverse h l z.1.symm (f.hub h)) (by exact True.intro)
  rcases activate h m z large with w|w|w|w
  · exact (f.hinge h w).1 ⟨v,l⟩
  · exact (f.ab.hinge h w).1 ⟨v,l⟩
  · exact f.wing h w ⟨v,l⟩
  · exact f.ij.wing h w ⟨v,l⟩

theorem side_pair (h : Double L) (n : 2≤many L s) (f : Frame L s u t j a b c)
    (r : Ready L t) : 12≤joint L s t ∧ nGap L t 5=0 := by
  obtain ⟨v,l⟩ := r
  have z := f.sep
  have p := Violet.reverse h l z.1.symm (f.side h)
  exact ⟨rim_large h n z.1 p (by exact True.intro),
    no_gap z (linked h n z.1 (p.link h) (by exact True.intro))⟩

theorem partner (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (f : Frame L s u t j a b c) (r : Ready L t) : Ready L j := by
  have y := (side_pair h n f r).1
  have w := f.hinge h r
  exact (activate h m f.sep y).resolve_right (by
    rintro (l|l|l)
    · exact w.1 l
    · exact w.2.1 l
    · exact w.2.2 l)

end Ternary.Chough
