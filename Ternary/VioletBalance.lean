import Ternary.VioletLine

/-! Recognize the central and J cuts from an individual four-face. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t b c i j : I} {u v : Letter}

theorem balance (q : Six s t b c i j) (L : List (Box 6)) (u v : Letter) :
    inspect L s u t v (col b) + inspect L s u t v (col c) +
    inspect L s u t v (col i) + inspect L s u t v (col j) = inspect L s u t v wt1 := by
  simp only [inspect,← total_plus]
  apply congrArg (total L); funext x
  simp only [← Nat.mul_add,col,wt1]
  split
  · have := q.mass x
    have n : bit x b+bit x c+bit x i+bit x j=1 := by omega
    rw [n]
  · simp

theorem centre (p : Frame L s u t b c i j) (h : Double L) (v : Letter) :
    inspect L s u c v wt0 = 2 := by
  have z : Ration (fun w => inspect L s u c w wt0) 6 3 :=
    p.atC wt0 (fun a b _ i j => if a+b+i+j=0 then 1 else 0) (fun _ => rfl)
  exact tightC z (fun w => (law h p.sep.2.2.1 u w).even) v

theorem right (p : Frame L s u t b c i j) (h : Double L) (v : Letter) :
    inspect L s u i v wt0 = 0 ∧ inspect L s u i v wt1 = 9 ∧
    6 ≤ inspect L s u i v (col j) ∧
    ∀ r, s≠r → i≠r → 6 ≤ inspect L s u i v (col r) → r=j := by
  have z : Ration (fun w => inspect L s u i w wt0) 0 0 :=
    p.atJ wt0 (fun a b c _ j => if a+b+c+j=0 then 1 else 0) (fun _ => rfl)
  have n : Ration (fun w => inspect L s u i w wtSize) 65 41 :=
    p.atJ wtSize (fun _ _ _ _ _ => 1) (fun _ => rfl)
  have a : Ration (fun w => inspect L s u i w wt1) 27 15 :=
    p.atJ wt1 (fun a b c _ j => if a+b+c+j=1 then 1 else 0) (fun _ => rfl)
  have k : Ration (fun w => inspect L s u i w (col j)) 24 12 :=
    p.atJ (col j) (fun a b c _ j => if a+b+c+j=1 then j else 0) (fun _ => rfl)
  have f := p.sep
  have g : Six s i t b c j := by
    obtain ⟨vst,vsb,vsc,vsi,vsj,vtb,vtc,vti,vtj,vbc,vbi,vbj,vci,vcj,vij,full⟩ := f
    refine ⟨vsi,vst,vsb,vsc,vsj,vti.symm,vbi.symm,vci.symm,vij,vtb,vtc,vtj,vbc,vbj,vcj,?_⟩
    intro k0
    rcases full k0 with h|h|h|h|h|h <;> simp [h]
  have w (u' : Letter) := balance g L u u'
  obtain ⟨y,q⟩ := tightJ n a k (fun w => law h g.1 u w)
    (fun v => by have := w v; omega) v
  refine ⟨z.zero v,y,q,?_⟩
  intro r e d r6
  have := w v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f
  rcases all r with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | omega

end Ternary.Violet
