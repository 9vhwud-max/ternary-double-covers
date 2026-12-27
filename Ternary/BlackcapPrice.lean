import Ternary.AnhingaBound

/-! An integer price for a transverse position of a three-axis grid. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
/-! The shift lets the search operate entirely on natural numbers. -/

def base : Nat := 2000000

def lowFilter (m x y : Nat) : Nat :=
  if m=4 then
    if x=2 then (if y=4 then 165786 else if y=3 then 153357 else 0) else 0
  else if m=5 then
    if x=2 then (if y=4 then 90478 else if y=3 then 285476 else 0)
    else if x=3 ∧ y=3 then 358305 else 0
  else if m=2 ∧ x=2 ∧ y=2 then 67843
  else if m=3 ∧ x=2 ∧ y=3 then 93639
  else 0

def highFilter (m x y : Nat) : Nat :=
  if m=4 ∧ x=4 ∧ y=4 then 99645
  else if m=5 ∧ x=4 then (if y=4 then 258940 else if y=5 then 103214 else 0)
  else if m=6 then
    if x=4 then (if y=6 then 27645 else if y=5 then 30622 else 0)
    else if x=5 ∧ y=5 then 42044 else 0
  else 0

def thin (m i j : Nat) := 38321+lowFilter m (min i j) (max i j)
def thick (m i j : Nat) := highFilter m (min i j) (max i j)

def lightFee (w a aa d h : Nat) : Nat :=
  base+(2*w+72454)*h+35379*a+62229*d*a-
    (w+35803+112732*aa+15240*h*a+62229*d*(h+1))

def heavyFee (w b bb h z : Nat) : Nat :=
  base+6470+91446*bb+82293*h*b+w*(4*z+3*h)-
    (17441*h+121900*h*bb+48958*b+3*w)

def bit (r s : Nat) : Nat := if r=s then 1 else 0

def positiveFee (p i j h m z : Nat) : Nat :=
  if p=1 then
    lightFee (thin m i j) (i%2+j%2) (i%2*(j%2)) (bit i 3+bit j 3) h
  else
    heavyFee (if p=2 then thick m i j else 0)
      (2-(i%2+j%2)) ((1-i%2)*(1-j%2)) h z

def exactVacant (r s t e f g : Nat) : Nat :=
  base+105000*r*s+477750*(f*s+g*r)-
    (183750*r*s*(t+e)+7500*(r+s)+1242150*f*g)

def cheapVacant (r s c : Nat) : Nat :=
  base-(78750*r*s+7500*(r+s)+286650*c)

def fee (p i j h m z v : Nat) : Nat :=
  149496*p+(if p=0 then v else positiveFee p i j h m z)-311450*h

theorem vacant_rebate (r s t e f g c : Nat)
    (ht : t+e≤1)
    (hf : f≤r) (hg : g≤s) (hc : f*g≤c) :
    cheapVacant r s c ≤ exactVacant r s t e f g := by
  have u := Nat.mul_le_mul_left (r*s) ht
  have v := Nat.mul_le_mul_left f hg
  have w := Nat.mul_le_mul_right g hf
  unfold cheapVacant exactVacant
  grind

theorem swivel (p i j h m z v : Nat) : fee p i j h m z v=fee p j i h m z v := by
  simp only [fee,positiveFee,thin,thick,Nat.min_comm i j,Nat.max_comm i j,
    Nat.add_comm (i%2) (j%2),Nat.add_comm (bit i 3) (bit j 3),
    Nat.mul_comm (i%2) (j%2),Nat.mul_comm (1-i%2) (1-j%2)]

theorem slot_limit : thin m i j ≤ 396626 ∧ thick m i j ≤ 258940 := by
  unfold thin thick lowFilter highFilter
  constructor <;> (repeat' first | split | omega)

end Ternary.Blackcap
