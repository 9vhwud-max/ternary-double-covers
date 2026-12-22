import Ternary.LimeAxis
import Ternary.LimeHue

/-! The eight-occurrence obstruction and descent in every dimension. -/
namespace Ternary.Lime
open Lower Chart DawnMix CometCore CometInd HaloAxis JadeDist Active Active.Refine
set_option maxHeartbeats 2600000
variable {d : Nat}

theorem demand {A M : List (Box d)} (h : Mixed A M) {k : Nat}
    (e : A.length + M.length + k ≤ 2^d) : (A.length+k)*2^d ≤ CometCore.weight A := by
  have y : CometCore.bill A = CometCore.weight A := by
    have a : tally A = fun t => 2*inner A t := by
      funext t;have := EmberLift.twice h t;unfold inner;omega
    apply congrArg (census 1 1)
    funext x;rw [CometCore.load,bit,←mass_tally,a,mass_mul];omega
  have t := EmberLift.visible h
  rw [y] at t
  have u := Nat.mul_le_mul_left (2^d) e
  rw [Nat.mul_add,Nat.mul_add] at u
  rw [Nat.mul_comm,Nat.mul_add];omega

theorem noEight {A M : List (Box (d+1))} (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length=8) : False := by
  obtain ⟨i,x⟩ := allPairs lo h bad s
  have t := demand h (k:=1) (by omega)
  rw [s] at t
  exact Nat.not_lt_of_ge t (LimeHue.bound lo h bad s i x)

theorem descent {A M : List (Box (d+1))} (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length ≤ 8) :
    ∃ i v, (restrictList A i v).length+(restrictList M i v).length < 2^d := by
  apply Classical.byContradiction;intro no
  have localPrice : KiteCore.Local A M := KiteCore.faces
    (fun i v => Nat.le_of_not_gt fun lt => no ⟨i,v,lt⟩)
  have := Kite.eight h bad
  exact noEight localPrice h bad (by omega)

/-- No minimum dimension, no price minimality and no assumption
on ordinary pair supports. -/
theorem sparseFloor {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (small : A.length ≤ 8) : 2^D ≤ A.length+M.length := by
  induction D with
  | zero =>
    apply Nat.le_of_not_gt; intro bad
    have := Kite.eight h bad;omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨i,v,lt⟩ := descent h bad small
    have k : (restrictList A i v).length ≤ A.length := by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le
    exact Nat.not_lt_of_ge (ih (sliceMixed h i v) (by omega)) lt

theorem nine {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (bad : A.length+M.length < 2^D) : 9 ≤ A.length :=
  Nat.le_of_not_gt fun l => Nat.not_lt_of_ge (sparseFloor h (by omega)) bad

theorem firstNine (bad : ¬ ∀ D, Ordinary D) :
    ∃ d, 0 < d ∧ (∀ r, r < d+3 → Floor r) ∧
    ∃ A M : List (Box (d+3)), Tight A M ∧ 9 ≤ A.length ∧ A.length+M.length < 8*2^d := by
  obtain ⟨d,p,lo,A,M,h,b⟩ := Jade.first bad
  refine ⟨d,p,lo,A,M,h,?_,b⟩
  apply nine h.1.1
  rw [show 2^(d+2+1)=8*2^d by rw [show d+2+1=d+3 by omega,Nat.pow_add,Nat.mul_comm]]
  exact b

end Ternary.Lime
