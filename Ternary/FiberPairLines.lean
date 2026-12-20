import Ternary.FiberPairEleven

/-! Identifying the recursively defined line count with complete support lines. -/
namespace Ternary.FiberPair
open Lower Chart
variable {I : Ax} {L : Fam} {i : Nat}

def occupied (I : Ax) (L : Fam) (i : Nat) (x : W) : Nat :=
  if 0 < freq I L (put x i 0) ∧ 0 < freq I L (put x i 1) ∧ 0 < freq I L (put x i 2)
  then 1 else 0

def supportLines (I : Ax) (L : Fam) : Nat :=
  total I (fun i => weight (I.erase i) (occupied I L i))

theorem line_eq (h : Valid I L) (hd : I.Nodup) (hi : i ∈ I) :
    line I L i = weight (I.erase i) (occupied I L i) := by
  unfold line single
  apply congrArg (weight (I.erase i)); funext x
  unfold occupied
  have eq (v : Fin 3) : freq I L (put x i v) = freq (I.erase i) (cut L i v) x := by
    rw [freq_perm (bring hi),slice_freq hd.not_mem_erase]
  simp only [eq]
  have cap := size_cap h hd hi x
  dsimp only at cap
  have s (v : Fin 3) := split (fun b => hitOn (I.erase i) b x) L i v
  have := s 0; have := s 1; have := s 2
  have := split3 (fun b => hitOn (I.erase i) b x) L i
  simp only [freq,sum3] at *
  have key (p q : Prop) [Decidable p] [Decidable q] (e : p ↔ q) :
      (if p then 1 else 0 : Nat) = if q then 1 else 0 := by simp [e]
  apply key; omega

theorem supportLines_eq (h : Valid I L) (hd : I.Nodup) :
    supportLines I L = full I L := by
  unfold supportLines full
  exact congrArg List.sum (List.map_congr_left (fun _ hi => (line_eq h hd hi).symm))

theorem fourOrLess (h : Valid I L) (hd : I.Nodup) (he : I.length ≤ 4) :
    full I L ≤ 2^(I.length-1)*L.length := by
  rcases (show I.length = 0 ∨ I.length = 1 ∨ I.length = 2 ∨ I.length = 3 ∨ I.length = 4
    by omega) with e|e|e|e|e
  · have := class0 h hd e; unfold Good0 at this; omega
  · have := class1 h hd e; unfold Good1 at this; rw [e]; omega
  · have := class2 h hd e; unfold Good2 at this; rw [e]; omega
  · have := class3 h hd e; unfold Good3 at this; rw [e]; omega
  · rw [e]; exact (class4 h hd e).bounds.2.1

end Ternary.FiberPair
