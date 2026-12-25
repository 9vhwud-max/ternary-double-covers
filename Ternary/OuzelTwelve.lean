import Ternary.OuzelStar

/-! Remove three rows, and identify the unique numerical alternative at price 179. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Dunlin

def Twelve (a b c t e : Nat) : Prop :=
  (a=0 ∧ b=3 ∧ (
    (c=11 ∧ ((t=22 ∧ (e=17 ∨ e=19)) ∨ (t=24 ∧ e=12))) ∨
    (c=13 ∧ ((t=17 ∧ e=21) ∨ (t=19 ∧ e=16))) ∨
    (c=15 ∧ t=12 ∧ e=25) ∨ (c=17 ∧ t=5 ∧ e=34))) ∨
  (a=0 ∧ b=5 ∧ (
    (c=8 ∧ ((t=19 ∧ e=25) ∨ (t=21 ∧ e=20))) ∨
    (c=10 ∧ t=14 ∧ e=29))) ∨
  (a=0 ∧ b=7 ∧ c=5 ∧ t=16 ∧ e=33) ∨
  (a=2 ∧ b=0 ∧ c=14 ∧ t=15 ∧ e=24)

theorem remaining (h : Double A) :
    rate A<182 ↔ Twelve (C A 0) (C A 1) (C A 2) (C A 3) (C A 4) := by
  rw [low_iff h]
  unfold rare Fifteen Twelve
  have z : ¬(C A 0=0 ∧ C A 1=3 ∧ C A 2=11 ∧ C A 3=20 ∧ C A 4≤24) := by
    rintro ⟨a,b,c,t,p⟩
    have := lines h a b c t; omega
  have u : ¬(C A 0=2 ∧ C A 1=0 ∧ C A 2=12 ∧ C A 3=20 ∧ C A 4≤20) := by
    rintro ⟨a,b,c,t,p⟩
    have := two h a b c t; omega
  refine ⟨?_,?_⟩
  · intro p
    rcases p with ⟨a,b,r⟩|r|r|⟨a,b,r⟩
    · left; refine ⟨a,b,?_⟩
      rcases r with ⟨c,⟨t,g⟩|g⟩|g
      · exact False.elim (z ⟨a,b,c,t,by omega⟩)
      · exact Or.inl ⟨c,g⟩
      · exact Or.inr g
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Or.inl r))
    · rcases r with ⟨c,t,e⟩|g
      · exact False.elim (u ⟨a,b,c,t,by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a,b,g⟩))
  · intro p
    rcases p with ⟨a,b,r⟩|r|r|⟨a,b,g⟩
    · left; refine ⟨a,b,?_⟩
      rcases r with ⟨c,g⟩|g
      · exact Or.inl ⟨c,Or.inr g⟩
      · exact Or.inr g
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Or.inl r))
    · exact Or.inr (Or.inr (Or.inr ⟨a,b,Or.inr g⟩))

theorem floor (h : Double A) : 179≤rate A := by
  by_cases g : rate A<182
  · have p := (remaining h).mp g
    unfold Twelve at p; unfold rate; omega
  omega

theorem cheap (h : Double A) (g : rate A=179) :
    C A 0=0 ∧ C A 1=3 ∧ C A 2=11 ∧ C A 3=22 ∧ C A 4=17 := by
  have p := (remaining h).mp (by omega)
  unfold Twelve at p; unfold rate at g; omega

theorem discount3 (h : Double A) : loss A≤3*hits A := by
  have := floor h
  unfold loss hits; split <;> omega

end Ternary.Ouzel
