import Ternary.OpalTable
import Ternary.Nova

/-! The simultaneous child price, without assuming that the axis is tricolour. -/
namespace Ternary.Opal
open Lower Chart DawnMix CometCore HaloAxis KiteFace KiteCore MintDual
set_option maxHeartbeats 4300000
variable {d : Nat} {A : List (Box (d+1))}

private theorem row (p q m : Fin 3 → Nat) (f : Nat)
    (e : ∀ v, p v + m v + f = 15 + q v)
    (x : sum3 p + f = 15) (y : sum3 q = f) :
    ∃ j, 3*p j+f ≤ 15 ∧ ∀ v, 2*p j ≤ m v ∧ m v+p j ≤ 15 ∧ p j ≤ p v := by
  have k : ∃ j, p j ≤ p 0 ∧ p j ≤ p 1 ∧ p j ≤ p 2 := by
    by_cases u : p 0 ≤ p 1 ∧ p 0 ≤ p 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1 ≤ p 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,l⟩ := k
  unfold sum3 at x y
  refine ⟨j,by omega,fun v => ?_⟩
  have := e v
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

private theorem add (T n b W F S : Nat) (m B : Fin 3 → Nat)
    (sp : W = F + sum3 B) (h : F ≤ S + T*b)
    (u : 16*S ≤ T*basic n) (w : ∀ v, 16*B v ≤ T*basic (m v)) :
    16*W ≤ T*bill n (m 0) (m 1) (m 2) b := by
  have := w 0;have := w 1;have := w 2
  simp only [sum3,bill,Nat.mul_add,Nat.mul_left_comm T 16] at sp ⊢
  omega

theorem price (h : Twice A) (s : A.length=15) (i : Fin (d+1))
    (ch : Changes A i) (l : 2 ≤ total A (flag i)) :
    CometCore.weight A < 17*2^(d+1) ∧
    (3 ≤ total A (flag i) → (total A (flag i)=3 → ∀ v, amount A i v=1) →
      16*2^(d+1) ≤ CometCore.weight A →
      cases15 (total A (flag i)) (restrictList A i 0).length
        (restrictList A i 1).length (restrictList A i 2).length) := by
  have p : ∀ t, tally A t % 2=0 := fun t => by have := h t;omega
  have hi := NovaChain.fewer i ch
  have m := NovaChain.change h i ch
  have e := LimeProfile.balance A i
  have a := LimeCore.split A i
  have r := NovaCover.lengths A i
  simp only [LimeFree.hueSize,LimeProfile.singles,s] at e a r hi m
  obtain ⟨j,b,k⟩ := row (fun v => (hue A i v).length) (amount A i)
    (fun v => (restrictList A i v).length) _ e a (classLength A i)
  have g (v) := And.intro (m v) (And.intro (Mint.noUnit (LimeProfile.fixed p i v))
    (And.intro (k v).1 (k v).2.1))
  have y := table _ _ _ _ _ l hi (g 0) (g 1) (g 2) r b
  have z := Nova.rate d (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
  rw [LimeProfile.singles] at z
  have t := add _ _ _ _ _ _ (fun v => (restrictList A i v).length)
    (fun v => NovaCover.weight (restrictList A i v))
    (NovaCover.split A i) (NovaCover.charge p i j) z
    (fun v => Nova.rate d (LimeProfile.fixed p i v) (by have := m v;omega))
  have := NovaCover.dominates A
  have c := Nat.mul_lt_mul_of_pos_left y.1 (Nat.two_pow_pos d)
  rw [Nat.pow_succ]
  refine ⟨by omega,fun q w big => y.2 q ?_ ?_⟩
  · intro eq
    have u (v) : (restrictList A i v).length+(hue A i j).length ≤ 13 := by
      have := e v;have := (k v).2.2;have := w eq v;omega
    exact ⟨u 0,u 1,u 2⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  omega

theorem weak (h : Twice A) (s : A.length=15) (i : Fin (d+1))
    (ch : Changes A i) (l : 2 ≤ total A (flag i)) :
    CometCore.weight A < 17*2^(d+1) := (price h s i ch l).1

end Ternary.Opal
