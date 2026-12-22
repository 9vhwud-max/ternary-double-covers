import Ternary.Gale
import Ternary.HaloClipCutPrice

/-! A projected singleton test. No common pair axes are required. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 2200000
variable {α : Type} (L : List α) (u v w : α → Side) (m : α → Nat)

def inc (j k : I) := total L fun b => (v b).hit j * (w b).hit k * m b
def raw (j k : I) := total L fun b => (2-size (u b))*(v b).hit j*(w b).hit k*m b
def z (j k : I) := (raw L u v w m j k / 2) % 2
def charge := tri fun j => tri (z L u v w m j)
def unit (j : I) := total L fun b => (2-size (u b))*(v b).hit j*(m b%2)
def single := total L fun b => (2-size (u b))*(m b%2)
def dual := total L fun b => size (v b)*size (w b)*(m b%2)
def marks (j k : I) := inc L v w (fun b => m b%2) j k

theorem count (j k : I) :
    tri (fun i => arr L u v w m i j k) + raw L u v w m j k = 2*inc L v w m j k := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have f := Flare.sizes (u b)
    have h := congrArg (fun q => q*(v b).hit j*(w b).hit k*m b)
      (show size (u b)+(2-size (u b))=2 by omega)
    simp only [size,tri,Nat.add_mul] at h
    simp only [tri,arr,raw,inc,total_cons,size] at ih ⊢
    grind

theorem half (j k : I) :
    raw L u v w m j k =
    2*raw L u v w (fun b => m b / 2) j k + lineVal L u v w m j k := by
  unfold raw lineVal
  rw [←total_scale,←total_plus]
  apply congrArg (total L); funext b
  rw [Nat.mul_left_comm 2,←Nat.mul_add,Nat.div_add_mod]

theorem incMod (j k : I) : inc L v w m j k % 2 = marks L v w m j k % 2 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [marks,inc,total_cons] at *
    rw [Nat.add_mod,Nat.add_mod (_ * (m b % 2)) (total L (fun b => (v b).hit j * (w b).hit k * (m b%2))),ih]
    simp [Nat.mul_mod]

theorem entry (i j k : I) :
    arr L u v w m i j k % 2 = arr L u v w (fun b => m b%2) i j k % 2 ∧
    arr L u v w (fun b => m b%2) i j k ≤ marks L v w m j k ∧
    lineVal L u v w m j k ≤ marks L v w m j k := by
  induction L with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons b L ih =>
    simp only [arr,marks,inc,lineVal,total_cons]
    refine ⟨?_,Nat.add_le_add ?_ ih.2.1,Nat.add_le_add ?_ ih.2.2⟩
    · simp only [arr] at ih
      rw [Nat.add_mod,Nat.add_mod (_ * (m b % 2)) (total L (fun b => (u b).hit i * (v b).hit j * (w b).hit k * (m b%2))),ih.1]
      simp [Nat.mul_mod]
    · have hh (s : Side) (i : I) : s.hit i = 0 ∨ s.hit i = 1 := by
        cases s with
        | one a | omitOne a => revert a i;decide
      rcases hh (u b) i with t|t <;> simp [t]
    · rcases Flare.sizes (u b) with t|t <;> simp [t]

theorem rowTotal (j : I) :
    tri (marks L v w m j) + unit L w v m j =
      2*total L (fun b => (v b).hit j*(m b%2)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have f := Flare.sizes (w b)
    have h := congrArg (fun q => q*(v b).hit j*(m b%2))
      (show size (w b)+(2-size (w b))=2 by omega)
    simp only [size,tri,Nat.add_mul] at h
    simp only [tri,marks,inc,unit,total_cons,size] at ih ⊢
    grind

theorem both :
    tri (fun j => tri (marks L v w m j)) = dual L v w m ∧
    tri (unit L w v m) ≤ 2*single L w m := by
  induction L with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons b L ih =>
    have f := Nat.mul_le_mul_right ((2-size (w b))*(m b%2))
      (show size (v b) ≤ 2 by have := Flare.sizes (v b);omega)
    simp only [tri,marks,inc,dual,unit,single,total_cons,size] at *
    constructor <;> grind

variable {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem line (h : fits A M u v w m) (j k : I) :
    (marks A v w m j k + lineVal M u v w m j k + z A u v w m j k)%2 = 1 ∧
    lineVal A u v w m j k % 2 = 0 ∧
    6 ≤ 2*marks A v w m j k + lineVal A u v w m j k +
      6*lineVal M u v w m j k + 6*z A u v w m j k := by
  have a := count A u v w m j k
  have e := lineMod M u v w m j k
  have f := incMod A v w m j k
  have g := count A u v w (fun b => m b%2) j k
  change _ + lineVal A u v w m j k = 2*marks A v w m j k at g
  have := entry A u v w m 0 j k
  have := entry A u v w m 1 j k
  have := entry A u v w m 2 j k
  have := h 0 j k;have := h 1 j k;have := h 2 j k
  have d : (marks A v w m j k + lineVal M u v w m j k + z A u v w m j k)%2 = 1 := by
    unfold z
    simp only [tri] at *
    omega
  have r := lineMod A u v w m j k
  have l : lineVal A u v w m j k %2 = 0 := by simp only [tri] at *;omega
  refine ⟨d,l,?_⟩
  have e0 (i : I) : arr A u v w (fun b => m b%2) i j k %2 = 0 := by
    rw [←(entry A u v w m i j k).1]
    have := h i j k;omega
  have t0 := e0 0;have t1 := e0 1;have t2 := e0 2
  clear a e f r e0 h
  simp only [tri] at g
  by_cases y : marks A v w m j k = 1 <;> omega

end Ternary.Halo
