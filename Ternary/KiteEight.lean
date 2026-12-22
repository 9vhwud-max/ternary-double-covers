import Ternary.KiteSevenAxis
import Ternary.KiteFaceSeven
import Ternary.JadeTight

/-! An unconditional strengthening at the first failing dimension:
seven ordinary occurrences no longer suffice, even for a unit deficit. -/
namespace Ternary.Kite
open Lower Chart DawnMix CometCore CometInd HaloAxis JadeDist
set_option maxHeartbeats 2600000
variable {d : Nat}

theorem noSeven {A M : List (Box (d+1))} (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length=7) : False := by
  have e := denseSeven lo h bad s
  have u (i : Fin (d+1)) : ∃ v, ∀ b ∈ A, axis b i = .one v := by
    rcases uniformAxis lo h bad s i with pair|f
    · exact False.elim (Nat.not_lt_of_ge e (KiteFace.seven lo h bad i pair s))
    exact f
  obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil (l:=A) (by intro z;rw [z] at s;contradiction)
  obtain ⟨x,t⟩ := inside b
  have k (c) (n : c ∈ A) : c=b := by
    apply same;intro i
    obtain ⟨v,w⟩ := u i
    exact (w c n).trans (w b m).symm
  have p := total_le A (fun _ => 1) (fun c => hit c x)
    (fun c n => by rw [k c n,t];exact Nat.le_refl _)
  rw [total_const,Nat.one_mul] at p
  change A.length ≤ tally A x at p
  have := h x;omega

theorem descent {A M : List (Box (d+1))} (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length ≤ 7) :
    ∃ i v, (restrictList A i v).length+(restrictList M i v).length < 2^d := by
  apply Classical.byContradiction;intro no
  have localPrice : KiteCore.Local A M := KiteCore.faces
    (fun i v => Nat.le_of_not_gt fun lt => no ⟨i,v,lt⟩)
  have := EmberLift.sizeSeven h bad
  exact noSeven localPrice h bad (by omega)

/-- No minimum dimension, no price minimality and no assumption
on ordinary pair supports. -/
theorem sparseFloor {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (small : A.length ≤ 7) : 2^D ≤ A.length+M.length := by
  induction D with
  | zero =>
    apply Nat.le_of_not_gt; intro bad
    have := EmberLift.sizeSeven h bad;omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨i,v,lt⟩ := descent h bad small
    have k : (restrictList A i v).length ≤ A.length := by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le
    exact Nat.not_lt_of_ge (ih (sliceMixed h i v) (by omega)) lt

theorem eight {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (bad : A.length+M.length < 2^D) : 8 ≤ A.length :=
  Nat.le_of_not_gt fun l => Nat.not_lt_of_ge (sparseFloor h (by omega)) bad

theorem firstEight (bad : ¬ ∀ D, Ordinary D) :
    ∃ d, 0 < d ∧ (∀ r, r < d+3 → Floor r) ∧
    ∃ A M : List (Box (d+3)), Tight A M ∧ 8 ≤ A.length ∧ A.length+M.length < 8*2^d := by
  obtain ⟨d,p,lo,A,M,h,b⟩ := Jade.first bad
  refine ⟨d,p,lo,A,M,h,?_,b⟩
  apply eight h.1.1
  rw [show 2^(d+2+1)=8*2^d by rw [show d+2+1=d+3 by omega,Nat.pow_add,Nat.mul_comm]]
  exact b

end Ternary.Kite
