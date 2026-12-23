import Ternary.OpalQuietStrip
import Ternary.NovaRate

/-! Excluding a quiet coordinate at ordinary size fifteen. -/
namespace Ternary.OpalQuiet
open Lower Chart DawnMix CometCore HaloAxis KiteCore
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem allowance {L : List (Box d)} (p : Twice L) (s : L.length ≤ 14) :
    8*CometCore.weight L ≤ 2^d*(8*L.length + (if 9 ≤ L.length then 15 else 0)) := by
  have a := Nova.rate d (A:=L) (fun t => by have := p t;omega) s
  have z := NovaCover.dominates L
  have k : MintDual.basic L.length ≤ 2*(8*L.length + (if 9 ≤ L.length then 15 else 0)) :=
    (show ∀ n : Fin 15, MintDual.basic n.val ≤
      2*(8*n.val+(if 9 ≤ n.val then 15 else 0)) by decide) ⟨L.length,by omega⟩
  have e := Nat.mul_le_mul_left (2^d) k
  rw [Nat.mul_left_comm (2^d) 2] at e
  omega

theorem concentrated (h : Mixed A M) (s : A.length=15) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) (i : Fin (d+1)) (quiet : ¬Changes A i) :
    ∃ v, amount A i v=15 := by
  have r := countCap A i
  have t := demand h quiet (room h i lo bad)
  apply Classical.byContradiction;intro no
  have e (v : Fin 3) : 8*CometCore.weight (bucket A i (.one v)) ≤
      2^d * (8*amount A i v + (if 9 ≤ amount A i v then 15 else 0)) := by
    apply allowance (classTwice (EmberLift.twice h) quiet _)
    change amount A i v ≤ 14
    have n : amount A i v ≠ 15 := fun y => no ⟨v,y⟩
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 at r <;> omega
  have x := e 0;have y := e 1;have z := e 2
  have := Nat.two_pow_pos d
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm (2^d) 8] at r t x y z
  split at x <;> split at y <;> split at z <;> omega

theorem aligned (h : Mixed A M) (s : A.length=15) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) (i : Fin (d+1)) (quiet : ¬Changes A i) :
    (∃ v, ∀ b ∈ A, axis b i=.one v) ∧ 17*2^(d+1) ≤ CometCore.weight A := by
  obtain ⟨v,e⟩ := concentrated h s bad lo i quiet
  have t := countCap A i
  have k : total A (flag i) = 15 := by
    rw [←classLength]
    change sum3 (amount A i)=15
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      unfold sum3 at t ⊢ <;> omega
  constructor
  · refine ⟨v,?_⟩
    unfold amount bucket at e
    rw [List.length_map,←s] at e
    have l := List.length_filter_eq_length_iff.mp e
    exact fun b m => of_decide_eq_true (l b m)
  have y := room h i lo bad
  rw [k] at y
  have b := Nat.mul_le_mul_left (2^d) y
  have c := KiteCore.starPrice h i
  have r := LimeCore.twiceStar (EmberLift.twice h) i
  rw [Nat.pow_succ]
  grind

theorem changes
    (bound : ∀ {r : Nat} {B : List (Box (r+1))}, Twice B → B.length = 15 →
      ∀ i, Changes B i → 2 ≤ total B (flag i) → CometCore.weight B < 17*2^(r+1))
    (h : Mixed A M) (s : A.length=15) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) (i : Fin (d+1)) : Changes A i := by
  apply Classical.byContradiction;intro quiet
  have t := (aligned h s bad lo i quiet).2
  have p := EmberLift.twice h
  refine Nat.not_lt_of_ge t (thin p s ?_)
  intro j
  by_cases u : Changes A j
  · left
    apply Mint.pairs
    have no := Mint.noUnit (LimeFree.evenSingles (A:=A) (fun x => by have := p x;omega) j)
    rw [LimeProfile.singles] at no
    have e : ¬ 2 ≤ total A (flag j) := fun y => Nat.not_lt_of_ge t (bound p s j u y)
    omega
  exact Or.inr (aligned h s bad lo j u).1

end Ternary.OpalQuiet
