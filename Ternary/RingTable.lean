import Ternary.RingLaw

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {a : Fin 6} {M : Fin 5 → Fin 5}

/-- External pairs 11,12,21,22 have codes 0,1,2,3; reserve 4 for an absent wing. -/
def digits (a : Fin 6) (i : Fin 5) : Fin 3 :=
  match a with
  | 0 => stripe 1 i
  | 1 => stripe 2 i
  | 2 => if i=4 then 2 else 1
  | 3 => if i=4 then 1 else 2
  | 4 => 1
  | 5 => 2

def hitCode (u v : Fin 3) : Fin 5 :=
  if u=1 then (if v=1 then 0 else 1) else (if v=1 then 2 else 3)

def desired (a : Fin 6) (i : Fin 5) : Fin 5 :=
  hitCode (digits a (i+2)) (digits a (i+4))

def val1 (i j : Fin 5) : Nat := if i=j then 1 else 0

def test (a : Fin 6) (i j k l m : Fin 5) : Nat :=
  if a=2 then (if j=0 ∧ l=0 ∧ m=0 then 1 else 0)
  else if a=3 then (if j=3 ∧ l=3 ∧ m=3 then 1 else 0)
  else if 2 ≤ val1 i (desired a 0) + val1 j (desired a 1) +
      val1 k (desired a 2) + val1 l (desired a 3) + val1 m (desired a 4) then 1 else 0

def part (a b c d e : Fin 5) :=
  test 0 a b c d e + test 1 a b c d e + test 2 a b c d e + test 3 a b c d e

def score5 (a b c d e : Fin 5) :=
  part a b c d e + part b c d e a + part c d e a b + part d e a b c + part e a b c d +
  test 4 a b c d e + test 5 a b c d e

def miss (i : Fin 5) := if i=4 then 1 else 0

set_option maxHeartbeats 8000000 in
theorem table5 : ∀ a b c d e : Fin 5,
    2 ≤ score5 a b c d e + miss a + miss b + miss c + miss d + miss e := by decide +kernel

def testAt (M : Fin 5 → Fin 5) (r : Fin 5) (a : Fin 6) :=
  if 4 ≤ a ∧ r ≠ 0 then 0 else test a (M (r+0)) (M (r+1)) (M (r+2)) (M (r+3)) (M (r+4))

theorem scoreAt (M : Fin 5 → Fin 5) :
    2 ≤ sumI (fun r => sumI (testAt M r)) + sumI (fun r => miss (M r)) := by
  let a := M 0; let b := M 1; let c := M 2; let d := M 3; let e := M 4
  let s (u v x y z : Fin 5) :=
    test 0 u v x y z + (test 1 u v x y z + (test 2 u v x y z + (test 3 u v x y z + (0+(0+0)))))
  change 2 ≤ ((test 0 a b c d e + (test 1 a b c d e + (test 2 a b c d e +
    (test 3 a b c d e + (test 4 a b c d e + (test 5 a b c d e + 0)))))) +
      (s b c d e a + (s c d e a b + (s d e a b c + (s e a b c d + 0))))) +
      (miss a + (miss b + (miss c + (miss d + (miss e+0)))))
  have := table5 a b c d e
  unfold score5 part at this
  unfold s
  omega

theorem digitNZ : ∀ a i, digits a i = 1 ∨ digits a i = 2 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem tableDistinct : ∀ r s : Fin 5, ∀ a z : Fin 6,
    (a < 4 ∨ r = 0) → (z < 4 ∨ s = 0) →
    digits a 0 = digits z (r+0-s) → digits a 1 = digits z (r+1-s) →
    digits a 2 = digits z (r+2-s) → digits a 3 = digits z (r+3-s) →
    digits a 4 = digits z (r+4-s) → r=s ∧ a=z := by decide +kernel

def Grid22 (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (Z : Fin 5 → Fin 6 → Window d) := ∀ r a, Plot x b c (rot f r) (digits a) (Z r a)

theorem disjoint22 {Z : Fin 5 → Fin 6 → Window d}
    (h : Peak L x b c) (w : Wheel L x b f) (j : Grid22 x b c f Z)
    {z : Fin 6} (m : testAt M r a ≠ 0) (n : testAt M s z ≠ 0)
    (e : Z r a = Z s z) : r=s ∧ a=z := by
  have eq (i : Fin 5) : digits a i = digits z (r+i-s) := by
    have l := (j r a).1 i
    have u := (j s z).1 (r+i-s)
    unfold rot at l u
    rw [show s + (r+i-s) = r+i from (by decide +kernel : ∀ p q : Fin 5, p+(q-p)=q) _ _] at u
    rw [e,u] at l
    exact letter_inj h (w.gold _) _ _ l.symm
  exact tableDistinct _ _ _ _ (by unfold testAt at m; split at m <;> omega) (by unfold testAt at n; split at n <;> omega)
    (eq 0) (eq 1) (eq 2) (eq 3) (eq 4)

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
