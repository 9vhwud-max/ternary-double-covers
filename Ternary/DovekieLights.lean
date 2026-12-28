import Ternary.DovekieCuts

/-! Track the four exceptional probes reached by all-pair heads. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

def lit (A : List (Box (d+1))) (y : Cut) : Prop :=
  ∃ b∈A, AllPair b.2 ∧ shows y b.1=1

def common (B : List (Box (d+2))) (y : Cut) : Prop :=
  ∀ v : Fin 3, lit (branch (some v) B) y

noncomputable def num (T : Cut → Prop) :=
  Greylag.four (fun y => if T y then 1 else 0)

noncomputable def width (A : List (Box (d+1))) := num (lit A)

theorem num_mono {S : Cut → Prop} (f : ∀ y, T y → S y) : num T≤num S := by
  apply four_mono
  intro u
  have := f u
  split <;> split <;> grind

theorem num_cap (T : Cut → Prop) : num T≤4 := by
  simp only [num,Greylag.four]
  split <;> split <;> split <;> split <;> decide

theorem width_common (B : List (Box (d+2))) (v : Fin 3) :
    num (common B) ≤ width (branch (some v) B) :=
  num_mono fun _ h => h v

theorem active (a : 0<width A) : live A=1 := by
  by_cases t : A=[]
  · subst A
    simp [width,num,Greylag.four,lit] at a
  simp [live,t]

theorem at_least_two (h : lit B y) :
    ∃ i, ∀ v, v≠i → lit (branch (some v) B) y := by
  obtain ⟨b,hb,p,s⟩ := h
  obtain ⟨g,i,e⟩ := Greenshank.pure_tail p
  refine ⟨i,fun v n => ⟨(b.1,b.2.2),take_member hb _ ?_,g,s⟩⟩
  rw [Goldcrest.at_letter,e]
  simp [Side.hit,n]

theorem spread_at (B : List (Box (d+2))) (y : Cut) :
    2*(if lit B y then 1 else 0)+(if common B y then 1 else 0) ≤
      (if lit (branch (some 0) B) y then 1 else 0) +
      (if lit (branch (some 1) B) y then 1 else 0) +
      (if lit (branch (some 2) B) y then 1 else 0) := by
  by_cases t : common B y
  · simp only [t,t 0,t 1,t 2,ite_true]
    split <;> decide
  rw [ite_eq_right t]
  by_cases g : lit B y
  · obtain ⟨i,r⟩ := at_least_two g
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · simp only [g,r 1 (by decide),r 2 (by decide),ite_true];omega
    · simp only [g,r 0 (by decide),r 2 (by decide),ite_true];omega
    · simp only [g,r 0 (by decide),r 1 (by decide),ite_true];omega
  rw [ite_eq_right g]
  exact Nat.zero_le _

theorem spread (B : List (Box (d+2))) :
    2*width B + num (common B) ≤ width (branch (some 0) B) +
      width (branch (some 1) B) + width (branch (some 2) B) := by
  have x := spread_at B (some 0)
  have y := spread_at B (some 1)
  have z := spread_at B (some 2)
  have t := spread_at B none
  simp only [width,num,Greylag.four]
  omega

end Ternary.Dovekie
