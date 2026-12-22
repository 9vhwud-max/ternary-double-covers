import Ternary.MintTwelve
import Ternary.MintLarger
import Ternary.MintQuiet

/-! Unit gaps and changing coordinates through fourteen occurrences. -/
namespace Ternary.Mint
open Lower Chart CometCore HaloAxis DawnMix
variable {D : Nat} {A M : List (Box D)}
set_option maxHeartbeats 2800000

theorem throughFourteen (p : ∀ t, tally A t % 2 = 0) (s : A.length ≤ 14) :
    8*CometCore.weight A ≤ 2^D*MintLarger.R A.length := by
  induction D with
  | zero =>
    have k := LimeChecker.bound p (fun i => Fin.elim0 i)
    have w : 4*A.length ≤ MintLarger.R A.length :=
      (show ∀ i : Fin 15, 4*i.val ≤ MintLarger.R i.val by decide) ⟨_,by omega⟩
    simp at k ⊢;omega
  | succ d ih =>
    by_cases e : A.length ≤ 12
    · rw [MintLarger.R,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact cap p e
    by_cases c : MintPure.Clean A
    · have z := MintChain.upper p c s
      have v : MintDual.basic A.length ≤ 2*MintLarger.R A.length := by
        rcases (show A.length=13 ∨ A.length=14 by omega) with a|a <;> rw [a] <;> decide
      have w := Nat.mul_le_mul_left (2^(d+1)) v
      rw [Nat.mul_left_comm (2^(d+1)) 2] at w;omega
    apply Classical.byContradiction;intro no
    apply c;intro i t
    apply pairs
    have u := noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at u
    by_cases l : 2 ≤ total A (flag i)
    · exact False.elim (no (MintLarger.mixed p (by omega) i t l
        (fun _ g a => ih g (by omega))))
    omega

theorem atMostOne (p : ∀ t, tally A t % 2 = 0) (s : A.length ≤ 14) :
    8*CometCore.weight A ≤ 2^D*(8*A.length + (if 9 ≤ A.length then 15 else 0)) := by
  apply Nat.le_trans (throughFourteen p s)
  apply Nat.mul_le_mul_left
  exact (show ∀ j : Fin 15, MintLarger.R j.val ≤
    8*j.val + (if 9 ≤ j.val then 15 else 0) by decide) ⟨A.length,by omega⟩

theorem unitGap (h : Mixed A M) (s : A.length ≤ 14) (bad : A.length+M.length < 2^D) :
    13 ≤ A.length ∧ A.length+M.length+1 = 2^D := by
  have a := thirteen h bad
  refine ⟨a,?_⟩
  apply Classical.byContradiction;intro z
  have w := atMostOne (A:=A) (fun t => by have := h t;omega) s
  rw [ite_eq_left (by omega)] at w
  have l := Nat.mul_le_mul_left 8 (Lime.demand h (k:=2) (by omega))
  have := Nat.two_pow_pos D
  grind

theorem allChanging {d : Nat} {L U : List (Box (d+1))}
    (h : Mixed L U) (s : L.length ≤ 14) (bad : L.length+U.length < 2^(d+1))
    (lo : KiteCore.Local L U) :
    d+1+2 ≤ L.length ∧ ∀ i, KiteCore.Changes L i := by
  have c := MintQuiet.changes h bad s lo
    (fun B p k => atMostOne (A:=B) (fun t => by have := p t;omega) k)
  refine ⟨?_,c⟩
  apply Nat.le_of_not_gt;intro z
  obtain ⟨i,u⟩ := KiteCore.normal h bad (by omega)
  exact u (c i)

theorem reduce {d : Nat} {L U : List (Box (d+1))}
    (h : Mixed L U) (s : L.length ≤ 14) (bad : L.length+U.length < 2^(d+1))
    (high : L.length < d+1+2) :
    ∃ i v, (restrictList L i v).length+(restrictList U i v).length < 2^d := by
  apply Classical.byContradiction;intro no
  have t := allChanging h s bad (KiteCore.faces
    (fun i v => Nat.le_of_not_gt fun lt => no ⟨i,v,lt⟩))
  omega

end Ternary.Mint
