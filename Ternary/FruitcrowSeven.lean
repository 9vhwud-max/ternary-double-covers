import Ternary.FruitcrowCosts

/-! The only possible seven-row profiles and a sharp lower bound for unions. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 220000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

def TightSeven (p x y z a b c q : Nat) :=
  p=3 ∧ x=0 ∧ y=0 ∧ z=0 ∧
    ((a=1 ∧ b=1 ∧ c=1 ∧ q=1) ∨
     (a=2 ∧ b=1 ∧ c=1 ∧ q=0) ∨
     (a=1 ∧ b=2 ∧ c=1 ∧ q=0) ∨
     (a=1 ∧ b=1 ∧ c=2 ∧ q=0))

theorem coarse {p l r q : Nat}
    (u : 1≤p) (e : p≤2 → 3≤l)
    (z : 27≤3*p+4*l+6*r) (w : 27≤p+2*l+6*r+18*q)
    (n : p+l+r+q≤7) :
    (p=3 ∧ l=0 ∧ r+q=4) ∨ (p=1 ∧ l=3 ∧ r=2 ∧ q=1) := by
  by_cases h : q=0
  · left
    have t : 3≤p := by
      apply Nat.le_of_not_gt;intro k;have := e (by omega);omega
    omega
  by_cases t : p≤2
  · have := e t
    right;omega
  left;omega

theorem numeric {p x y z a b c q : Nat} (h : Costs p x y z a b c q)
    (n : p+x+y+z+a+b+c+q≤7) : TightSeven p x y z a b c q := by
  unfold Costs at h
  obtain ⟨p0,g₁,g₂,g₃,f₁,f₂,f₃,u⟩ := h
  have e (i : p≤2) : 3≤x+y+z := by
    clear n f₁ f₂ f₃ u
    omega
  have t : 27≤3*p+4*(x+y+z)+6*(a+b+c) := by
    clear e g₁ g₂ g₃ u n
    omega
  have t₁ : 27≤p+2*(x+y+z)+6*(a+b+c)+18*q := by
    clear e g₁ g₂ g₃ n f₁ f₂ f₃ t
    omega
  have t₂ : p+(x+y+z)+(a+b+c)+q≤7 := by
    clear e g₁ g₂ g₃ t u f₁ f₂ f₃ t₁
    omega
  have j := coarse p0 e t t₁ t₂
  clear n t u t₁ t₂ e p0
  have w (l : x≤1) (k : y≤1) (s : z≤1)
      (v : p≤3) : a≥1 ∧ b≥1 ∧ c≥1 := by
    clear j g₁ g₂ g₃
    omega
  clear f₁ f₂ f₃
  rcases j with ⟨rfl,r,k⟩|⟨rfl,r,k,q₀⟩
  · have := w (by omega) (by omega) (by omega) (by omega)
    clear w g₁ g₂ g₃
    refine ⟨rfl,by omega,by omega,by omega,?_⟩
    by_cases l : q=1
    · exact .inl ⟨by omega,by omega,by omega,l⟩
    right
    by_cases i : a=2
    · exact .inl ⟨i,by omega,by omega,by omega⟩
    right
    by_cases j : b=2
    · exact .inl ⟨by omega,j,by omega,by omega⟩
    exact .inr ⟨by omega,by omega,by omega,by omega⟩
  have := w (by omega) (by omega) (by omega) (by omega)
  omega

def PatternSeven (V : List (List (Box 3))) :=
  TightSeven (freq V t0) (freq V t1) (freq V t2) (freq V t3)
    (freq V t4) (freq V t5) (freq V t6) (freq V t7)

theorem seven (h : Filled V) (n : V.length≤7) : PatternSeven V := by
  rw [card] at n
  exact numeric (projected h) n

theorem minimum (h : Filled V) : 7≤V.length := by
  apply Nat.le_of_not_gt;intro n
  have u := seven h (by omega)
  unfold PatternSeven TightSeven at u
  rw [card] at n
  obtain ⟨h₀,h₁,h₂,h₃,p⟩ := u
  rcases p with a|a|a|a <;> omega

theorem sharp :
    Drongo.WholeCube Drongo.seed ∧ Drongo.seed.length=7 ∧
    ∀ V : List (List (Box 3)), Filled V → 7≤V.length :=
  ⟨Drongo.seed_complete,rfl,fun _ h => minimum h⟩

end Ternary.Fruitcrow
