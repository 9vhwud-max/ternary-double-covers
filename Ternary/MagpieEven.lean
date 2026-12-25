import Ternary.MagpieCash

/-! The first two nonminimal odd costs, and the three remaining profiles in dimension six. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 680000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem even_bound (hd : 6≤d) (ev : d%2=0)
    (h : Double L) (a : C L 0=0) (b : C L 1=3)
    (q : C L 2=2*d+1 ∨ C L 2=2*d+3) :
    10*(d-1)*(2*d-1)+30 ≤ 5*d*C L 2+12*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have := joint hd H F (admissible ev H F (by omega))
  have := cash ev H F q
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]; omega

variable {A : List (Box 6)}

theorem six (h : Double A) (a : C A 0=0) (b : C A 1=3) :
    (C A 2=13 → 17≤C A 3) ∧ (C A 2=15 → 12≤C A 3) := by
  have g := Hazel.mod32 h
  rw [a,b] at g
  constructor <;> intro q
  · have := even_bound (by decide) (by decide) h a b (.inl q)
    omega
  · have := even_bound (by decide) (by decide) h a b (.inr q)
    omega

def Short (c t e : Nat) : Prop :=
    (c=11 ∧ t=20 ∧ e=20) ∨ (c=11 ∧ t=22 ∧ e=15) ∨ (c=13 ∧ t=17 ∧ e=19)

theorem three (h : Double A) :
    Skylark.W A+22=10*A.length ↔
    C A 0=0 ∧ C A 1=3 ∧ Short (C A 2) (C A 3) (C A 4) := by
  have w := Petrel.six_cases h
  have p := (Petrel.global_depth h).2
  have z := Dipper.depth h
  constructor
  · intro y
    obtain ⟨a,b,r⟩ := w.mp (Nat.le_of_eq y.symm)
    obtain ⟨u,v⟩ := six h a b
    refine ⟨a,b,?_⟩
    rcases r with ⟨i,j,k|k⟩|r|⟨i,j,k⟩|r|⟨i,j,k⟩
    · have := p.mpr ⟨a,b,i,j,k⟩; clear p w; omega
    · exact .inl ⟨i,j,k⟩
    · exact .inr (.inl r)
    · have := u i; clear p w; omega
    · exact .inr (.inr r)
    · have := v i; clear p w; omega
  rintro ⟨a,b,q⟩
  apply Nat.le_antisymm z
  apply w.mpr
  refine ⟨a,b,?_⟩
  rcases q with ⟨i,j,k⟩|r|r
  · exact .inl ⟨i,j,.inr k⟩
  · exact .inr (.inl r)
  · exact .inr (.inr (.inr (.inl r)))

end Ternary.Magpie
