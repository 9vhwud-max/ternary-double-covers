import Ternary.MintDual

/-! A three-letter arithmetic sieve for a changing coordinate at size fifteen. -/
namespace Ternary.Opal
open MintDual
set_option maxHeartbeats 8200000
set_option maxRecDepth 6000

def sparse (f x y : Nat) : Prop :=
  x=0 ∧ 15 < y+f ∧ y ≤ 3

instance (f x y : Nat) : Decidable (sparse f x y) := by unfold sparse;infer_instance

def cases15 (f x y z : Nat) : Prop :=
  (f=3 ∧ x=9 ∧ y=9 ∧ z=9) ∨
    sparse f x y ∨ sparse f x z ∨ sparse f y x ∨ sparse f y z ∨ sparse f z x ∨ sparse f z y

instance (f x y z : Nat) : Decidable (cases15 f x y z) := by unfold cases15;infer_instance

def bill (f x y z b : Nat) := basic f + (basic x+basic y+basic z) + 16*b

private def test (x y z : Nat) : Bool :=
  if 15 < x+y+z ∧ x+y+z ≤ 28 ∧ x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 then
    let f := 30-(x+y+z)
    let b := min ((15-f)/3) (min ((min x (min y z))/2) (15-max x (max y z)))
    let w := max x (max y z)
    let c := if f=3 then min b (13-w) else b
    decide (bill f x y z b < 544 ∧
      (3 ≤ f → (f=3 → w ≤ 13) → 512 ≤ bill f x y z c → cases15 f x y z))
  else true

private theorem cert : ∀ x y z : Fin 15, test x.val y.val z.val = true := by decide +kernel

theorem table (f x y z b : Nat) (lo : 2 ≤ f) (hi : f < 15)
    (hx : x < 15 ∧ x ≠ 1 ∧ 2*b ≤ x ∧ x+b ≤ 15)
    (hy : y < 15 ∧ y ≠ 1 ∧ 2*b ≤ y ∧ y+b ≤ 15)
    (hz : z < 15 ∧ z ≠ 1 ∧ 2*b ≤ z ∧ z+b ≤ 15)
    (all : f+(x+y+z)=30) (k : 3*b+f ≤ 15) :
    bill f x y z b < 544 ∧
      (3 ≤ f → (f=3 → x+b ≤ 13 ∧ y+b ≤ 13 ∧ z+b ≤ 13) →
       512 ≤ bill f x y z b → cases15 f x y z) := by
  have h : test x y z=true := cert ⟨x,hx.1⟩ ⟨y,hy.1⟩ ⟨z,hz.1⟩
  unfold test at h
  rw [ite_eq_left (by omega),show 30-(x+y+z)=f by omega] at h
  dsimp only at h
  replace h := of_decide_eq_true h
  unfold bill at h ⊢
  refine ⟨by omega, fun a t e => h.2 a (by omega) ?_⟩
  split <;> omega

end Ternary.Opal
