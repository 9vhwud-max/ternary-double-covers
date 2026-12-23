import Ternary.OpalBase

/-! A two-unit deficit at size sixteen forces a two-occurrence
fixed-letter restriction with a participating singleton. -/
namespace Ternary.OpalProfile
open Lower Chart DawnMix CometCore HaloAxis KiteFace KiteCore OpalBase
set_option maxHeartbeats 8600000
set_option maxRecDepth 6000
variable {d : Nat} {A : List (Box (d+1))}

private def bill (f x y z b : Nat) :=
  cardRate f + (cardRate x + cardRate y + cardRate z) + 16*b

private def test (x y z : Nat) : Bool :=
  if 16 < x+y+z ∧ x+y+z ≤ 29 ∧ x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 then
    let f := 32-(x+y+z)
    let b := min ((16-f)/3) (min ((min x (min y z))/2) (16-max x (max y z)))
    decide (576 ≤ bill f x y z b →
      f=15 ∧ min x (min y z)=0 ∧ max x (max y z)=15 ∧ (x=2 ∨ y=2 ∨ z=2))
  else true

private theorem cert : ∀ x y z : Fin 16, test x.val y.val z.val = true := by decide +kernel

theorem table (f x y z b : Nat) (lo : 3 ≤ f) (hi : f < 16)
    (hx : x < 16 ∧ x ≠ 1 ∧ 2*b ≤ x ∧ x+b ≤ 16)
    (hy : y < 16 ∧ y ≠ 1 ∧ 2*b ≤ y ∧ y+b ≤ 16)
    (hz : z < 16 ∧ z ≠ 1 ∧ 2*b ≤ z ∧ z+b ≤ 16)
    (all : f+(x+y+z)=32) (k : 3*b+f ≤ 16)
    (big : 576 ≤ cardRate f+(cardRate x+cardRate y+cardRate z)+16*b) :
    f=15 ∧ min x (min y z)=0 ∧ max x (max y z)=15 ∧ (x=2 ∨ y=2 ∨ z=2) := by
  have h : test x y z=true := cert ⟨x,hx.1⟩ ⟨y,hy.1⟩ ⟨z,hz.1⟩
  unfold test at h
  rw [ite_eq_left (by omega),show 32-(x+y+z)=f by omega] at h
  dsimp only at h
  apply of_decide_eq_true h
  unfold bill
  omega

private theorem row (p q m : Fin 3 → Nat) (f : Nat)
    (e : ∀ v, p v + m v + f = 16 + q v)
    (x : sum3 p + f = 16) (y : sum3 q = f) :
    ∃ j, 3*p j+f ≤ 16 ∧ ∀ v, 2*p j ≤ m v ∧ m v+p j ≤ 16 := by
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
    (u : 16*S ≤ T*cardRate n) (w : ∀ v, 16*B v ≤ T*cardRate (m v)) :
    16*W ≤ T*bill n (m 0) (m 1) (m 2) b := by
  have := w 0;have := w 1;have := w 2
  simp only [sum3,bill,Nat.mul_add,Nat.mul_left_comm T 16] at sp ⊢
  omega

theorem short (p : Twice A) (s : A.length=16) (g : 18*2^(d+1) ≤ CometCore.weight A)
    (i : Fin (d+1)) (ch : Changes A i) (l : 3 ≤ total A (flag i)) :
    ∃ v, 0 < amount A i v ∧ (restrictList A i v).length=2 := by
  have h : ∀ t, tally A t % 2=0 := fun t => by have := p t;omega
  have hi := NovaChain.fewer i ch
  have m := NovaChain.change p i ch
  have e := LimeProfile.balance A i
  have a := LimeCore.split A i
  have r := NovaCover.lengths A i
  simp only [LimeFree.hueSize,LimeProfile.singles,s] at e a r hi m
  obtain ⟨j,b,k⟩ := row (fun v => (hue A i v).length) (amount A i)
    (fun v => (restrictList A i v).length) _ e a (classLength A i)
  have u (v) := And.intro (m v) (And.intro (Mint.noUnit (LimeProfile.fixed h i v)) (k v))
  have z := OpalBase.rate (LimeFree.evenSingles h i) (by rw [LimeProfile.singles];omega)
  rw [LimeProfile.singles] at z
  have t := add _ _ _ _ _ _ (fun v => (restrictList A i v).length)
    (fun v => NovaCover.weight (restrictList A i v))
    (NovaCover.split A i) (NovaCover.charge h i j) z
    (fun v => OpalBase.rate (LimeProfile.fixed h i v) (by have := m v;omega))
  have big : 576 ≤ bill (total A (flag i)) (restrictList A i 0).length
      (restrictList A i 1).length (restrictList A i 2).length (hue A i j).length := by
    have := NovaCover.dominates A
    rw [Nat.pow_succ] at g
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    omega
  obtain ⟨q,_,_,w⟩ := table _ _ _ _ _ l hi (u 0) (u 1) (u 2) r b big
  rcases w with x|x|x
  · exact ⟨0,by have := e 0;omega,x⟩
  · exact ⟨1,by have := e 1;omega,x⟩
  exact ⟨2,by have := e 2;omega,x⟩

end Ternary.OpalProfile
