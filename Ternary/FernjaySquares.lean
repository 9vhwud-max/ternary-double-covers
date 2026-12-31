import Ternary.LarkjayBridge

/-! Vanishing mixed differences on a selected set of bits. -/
namespace Ternary.Fernjay
open Cycle Lift
set_option maxHeartbeats 7050000
set_option maxRecDepth 7056

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay

def slope (f : Bits d → Nat) (i : Fin d) (x : Bits d) : Int :=
  (f (put x i true) : Int)-f (put x i false)

def bend (f : Bits d → Nat) (i j : Fin d) (x : Bits d) : Int :=
  slope f i (put x j true)-slope f i (put x j false)

def Flat (E : Bits d) (f : Bits d → Nat) : Prop :=
  ∀ i j : Fin d, i≠j → E i=true → E j=true → ∀ x, bend f i j x=0

theorem independent (E : Bits d) (f : Bits d → Nat) (p : Flat E f)
    {i : Fin d} (e : E i=true) {x y : Bits d} (q : ∀ j, E j≠true → x j=y j) :
    slope f i x=slope f i y := by
  apply bridge (slope f i) (fun j => E j=true) _ q
  intro j m z a b
  by_cases u : i=j
  · subst j
    simp only [slope,twice]
  have r := p i j u e m z
  unfold bend at r
  cases a <;> cases b <;> omega

theorem shifted (E x : Bits d) (i : Fin d) (a : Bool) :
    shift E (put x i a)=put (shift E x) i (xor (E i) a) := by
  funext j
  by_cases e : j=i <;> simp [put,shift,e]

theorem flip_balance (E : Bits d) (f : Bits d → Nat) (p : Flat E f)
    {i : Fin d} (e : E i=true) (x : Bits d) (a b : Bool) :
    f (put x i a) + f (shift E (put x i a)) =
      f (put x i b) + f (shift E (put x i b)) := by
  have q : slope f i x=slope f i (shift E x) := by
    apply independent E f p e
    intro j m
    cases r : E j
    · simp [shift,r]
    exact (m r).elim
  unfold slope at q
  rw [shifted,shifted,e]
  cases a <;> cases b <;> simp only [Bool.true_xor,Bool.not_false,Bool.not_true] <;> omega

end Ternary.Fernjay
