import Ternary.MintRate
import Ternary.MintSix
import Ternary.MintClean

/-! Closing the nine-dimensional test, without enumerating masks. -/
namespace Ternary.Mint
open Lower Chart DawnMix CometCore MintTable

theorem six : SixBound := fun h i a b => MintSix.bound h i a b

theorem cap {D : Nat} {A : List (Box D)} (p : ∀ t, tally A t % 2 = 0)
    (small : A.length ≤ 12) : 8*CometCore.weight A ≤ 2^D*rate A.length :=
  evenRate six p small

theorem limit {D : Nat} {A M : List (Box D)} (h : Mixed A M) (s : A.length ≤ 12)
    {g : Nat} (price : A.length+M.length+g ≤ 2^D) : 8*(A.length+g) ≤ rate A.length := by
  have r := cap (A:=A) (fun t => by have := h t;omega) s
  have e := Nat.mul_le_mul_left 8 (Lime.demand h price)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  rw [Nat.mul_assoc,Nat.mul_comm (rate _)]
  exact Nat.le_trans e r

theorem elevenFloor {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (small : A.length ≤ 11) : 2^D ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  have a : A.length = 11 := Nat.le_antisymm small (Lime.eleven h bad)
  have u := limit h (by omega) (g:=1) (by omega)
  rw [a] at u;contradiction

theorem noFiveHundred :
    ¬ ∃ A M : List (Box 9), Mixed A M ∧ A.length=11 ∧ M.length=500 :=
  Lime.exactTest.mp fun _ _ _ h small => elevenFloor h small

theorem cleanTwelve {D : Nat} {A M : List (Box D)} (h : Mixed A M) (s : A.length=12)
    (bad : A.length+M.length < 2^D) : MintPure.Clean A :=
  MintClean.clean six h s bad (fun _ _ h' small => elevenFloor h' small)

end Ternary.Mint
