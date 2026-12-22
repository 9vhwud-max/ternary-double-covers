import Ternary.EmberPattern

/-! Three directional prices obtained by counting mask singletons
on a line or a plane, rather than every mask incidence. -/
namespace Ternary.FlarePick
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 2200000
variable {α : Type} (M : List α) (u v w : α → Side) (m : α → Nat)

def l (a b c : Side) := (2-size a)*size b*size c
def r (a b c : Side) := (2-size a)*size b*(2-size c)
def cheap (a b c : Side) := if size a=2 ∧ size b=2 ∧ size c=2 then 0 else 1
def bill := total M fun b => l (u b) (v b) (w b) * (m b%2)
def planeBill := total M fun b => r (u b) (v b) (w b) * (m b%2)
def left := total M fun b => cheap (u b) (v b) (w b) * (m b%2)

def lineVal (j k : I) := total M fun b =>
  (2-size (u b)) * (v b).hit j * (w b).hit k * (m b%2)
def row (j : I) := tri (lineVal M u v w m j)
def shadow (j : I) := total M fun b =>
  (2-size (u b)) * (v b).hit j * (2-size (w b)) * (m b%2)

private theorem sizeRule (s : Side) : size s = 1 ∨ size s = 2 := by
  cases s with
  | one a | omitOne a => revert a;decide

theorem budget :
    bill M u v w m + bill M v w u m + bill M w u v m ≤ 4*left M u v w m ∧
    planeBill M u v w m + planeBill M v w u m + planeBill M w u v m ≤ 3*left M u v w m := by
  induction M with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a M ih =>
    simp only [bill,planeBill,left,total_cons] at *
    rcases sizeRule (u a) with x|x <;> rcases sizeRule (v a) with y|y <;>
      rcases sizeRule (w a) with z|z <;> simp [l,r,cheap,x,y,z] at * <;> omega

theorem sums :
    tri (row M u v w m) = bill M u v w m ∧
    tri (shadow M u v w m) = planeBill M u v w m := by
  induction M with
  | nil => exact ⟨rfl,rfl⟩
  | cons a M ih =>
    simp only [row,tri,lineVal,bill,l,shadow,planeBill,r,size,total_cons] at *
    grind

theorem lineMod (j k : I) :
    tri (fun i => arr M u v w m i j k) % 2 = lineVal M u v w m j k % 2 := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    have q : (size (u a)*(v a).hit j*(w a).hit k*m a)%2 =
        ((2-size (u a))*(v a).hit j*(w a).hit k*(m a%2))%2 := by
      rcases sizeRule (u a) with y|y <;> rw [y] <;> grind
    unfold size tri at q

    simp only [tri,arr,lineVal,total_cons] at ih ⊢
    simp only [size,tri] at ih ⊢
    simp only [Nat.add_mul] at q
    omega

theorem shadowMod (j : I) : row M u v w m j % 2 = shadow M u v w m j % 2 := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    have q : ((2-size (u a))*(v a).hit j*size (w a)*(m a%2))%2 =
        ((2-size (u a))*(v a).hit j*(2-size (w a))*(m a%2))%2 := by
      rcases sizeRule (w a) with y|y <;> rw [y] <;> grind
    rw [show size (w a) = (w a).hit 0 + (w a).hit 1 + (w a).hit 2 by rfl] at q
    simp only [row,tri,lineVal,shadow,total_cons] at ih ⊢
    simp only [size,tri] at ih ⊢
    simp only [size,tri,Nat.mul_add,Nat.add_mul] at q
    omega

variable {A M : List α} {u v w : α → Side} {m : α → Nat}

def fits (A M : List α) (u v w : α → Side) (m : α → Nat) :=
  residual (arr A u v w m) (arr M u v w m)

theorem turn (h : fits A M u v w m) : fits A M v w u m := by
  have e (L : List α) (i j k) : arr L v w u m i j k = arr L u v w m k i j := by
    unfold arr;apply congrArg (total L);funext b;ac_rfl
  intro i j k;rw [e,e];exact h _ _ _

theorem lines (x : wide A u) (z : wide A w) (h : fits A M u v w m)
    (j : I) :
    row M u v w m j % 2 = 1 ∧
    ∀ i : I, 3 ≤ row M u v w m j + 2*flow A u v m i j := by
  have b := oddPlane x z h j
  have f (k) := lineMod M u v w m j k
  have p := f 0;have q := f 1;have r := f 2
  constructor
  · simp only [row,plane,tri] at *;omega
  intro i
  have g (k : I) : 1 ≤ lineVal M u v w m j k + stream A u v w m i j k := by
    have := f k
    have := h i j k
    have := streamMod A u v w m x i j k
    have := h 0 j k;have := h 1 j k;have := h 2 j k
    simp only [tri] at *
    omega
  have := g 0;have := g 1;have := g 2
  rw [←flows A u v w m z i j]
  unfold row tri;omega

theorem prices (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) :
    3 ≤ planeBill M u v w m ∧
    (∀ i : I, 9 ≤ bill M u v w m + 4*layer A u m i) := by
  have a := lines x z h 0
  have b := lines x z h 1
  have c := lines x z h 2
  rw [←(sums M u v w m).2,←(sums M u v w m).1]
  constructor
  · have := shadowMod M u v w m 0;have := shadowMod M u v w m 1
    have := shadowMod M u v w m 2
    unfold tri;omega
  intro i
  have := a.2 i;have := b.2 i;have := c.2 i
  have := layers A u v m y i
  unfold tri at *;omega

end Ternary.FlarePick
