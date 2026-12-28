import Ternary.WoodcockTest

/-! Bounds at an arbitrary coordinate, without assuming distinct singleton letters. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual

def Slot (n b x : Nat) := x≤n ∧ x≠1 ∧ b≤span n x

theorem test {n x y z f b : Nat} (s : n≤9)
    (l : 2≤f) (u : 3*b+f≤n) (e : f+(x+y+z)=2*n)
    (p : Slot n b x) (q : Slot n b y) (r : Slot n b z) :
    basic f+(basic x+basic y+basic z)+16*b≤2*lowerPeak n ∨
      (f=n ∧ (x=n ∨ y=n ∨ z=n)) := by
  unfold Slot at *
  have g : audit n x y z=true := by
    rcases show n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ok2 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok3 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok4 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok5 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok6 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok7 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok8 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact ok9 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  unfold audit at g
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at g
  simp only [decide_eq_true_eq] at g
  omega

theorem minimum {n f : Nat} {p q m : Fin 3 → Nat}
    (u : ∀ v, p v+m v+f=n+q v)
    (a : sum3 q=f) (e : f+sum3 m=2*n)
    (z : ∀ v, m v≠1) :
    ∃ y, 3*p y+f≤n ∧ ∀ v, Slot n (p y) (m v) := by
  obtain ⟨y,l⟩ : ∃ y, p y≤p 0 ∧ p y≤p 1 ∧ p y≤p 2 := by
    by_cases t : p 0≤p 1 ∧ p 0≤p 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1≤p 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  have := u 0;have := u 1;have := u 2
  unfold sum3 at *
  refine ⟨y,by omega,fun i => ?_⟩
  have zt := z i
  unfold Slot span
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> omega

end Ternary.Woodcock
