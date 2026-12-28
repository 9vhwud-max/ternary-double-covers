import Ternary.WheatearCases

/-! Choose the shortest child and the cheaper of the other two hues. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open MintDual

theorem cross_choice {n f : Nat} {p q m : Fin 3 → Nat}
    (a : ∀ v, p v+m v+f=n+q v)
    (s : sum3 q=f) (e : f+sum3 m=2*n) (k : f=3 → ∀ v, q v=1) :
    ∃ u v, v≠u ∧ m u=min (m 0) (min (m 1) (m 2)) ∧
      p v ≤ min (Shearwater.limit n f (m 0))
        (min (Shearwater.limit n f (m 1)) (Shearwater.limit n f (m 2))) := by
  have := a 0;have := a 1;have := a 2
  unfold sum3 at s e
  have w : ∃ u v t : Fin 3, u≠v ∧ u≠t ∧ v≠t ∧
      m u=min (m 0) (min (m 1) (m 2)) ∧ p v≤p t := by
    by_cases l : m 0≤m 1 ∧ m 0≤m 2
    · by_cases b : p 1≤p 2
      · exact ⟨0,1,2,by omega⟩
      exact ⟨0,2,1,by omega⟩
    by_cases l0 : m 1≤m 2
    · by_cases b : p 0≤p 2
      · exact ⟨1,0,2,by omega⟩
      exact ⟨1,2,0,by omega⟩
    by_cases b : p 0≤p 1
    · exact ⟨2,0,1,by omega⟩
    exact ⟨2,1,0,by omega⟩
  obtain ⟨u,v,t,x,y,z,b,l⟩ := w
  refine ⟨_,_,Ne.symm x,b,?_⟩
  have rel : (u=0 ∧ v=1 ∧ t=2) ∨ (u=0 ∧ v=2 ∧ t=1) ∨
      (u=1 ∧ v=0 ∧ t=2) ∨ (u=1 ∧ v=2 ∧ t=0) ∨
      (u=2 ∧ v=0 ∧ t=1) ∨ (u=2 ∧ v=1 ∧ t=0) :=
    (by decide +kernel : ∀ u v t : Fin 3, u≠v → u≠t → v≠t →
      (u=0 ∧ v=1 ∧ t=2) ∨ (u=0 ∧ v=2 ∧ t=1) ∨
      (u=1 ∧ v=0 ∧ t=2) ∨ (u=1 ∧ v=2 ∧ t=0) ∨
      (u=2 ∧ v=0 ∧ t=1) ∨ (u=2 ∧ v=1 ∧ t=0)) u v t x y z
  have pl : p u + p v + p t + f=n := by
    rcases rel with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  clear rel
  have down : ∀ j, m u ≤ m j := by
    intro j;rw [b]
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> omega
  have bound : ∀ j, q j ≤ f := by
    intro j
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> omega
  have w (j) : p v≤Shearwater.limit n f (m j) := by
    have mu := a u
    have z1 := a v
    have z2 := a t
    have z3 := down j
    have t0 : p v+m j+f≤n+q v ∨ p v+m j+f≤n+q t := by
      rcases (show j=u ∨ j=v ∨ j=t from
        (by decide +kernel : ∀ u v t j : Fin 3, u≠v → u≠t → v≠t →
          j=u ∨ j=v ∨ j=t) u v t j x y z) with rfl|rfl|rfl
      · have := down v;omega
      · omega
      omega
    unfold Shearwater.limit
    split
    · next h =>
      have := k h v;have := k h t;have := k h u;omega
    have := bound v;have := bound t;omega
  exact Nat.le_min.mpr ⟨w 0,Nat.le_min.mpr ⟨w 1,w 2⟩⟩

end Ternary.Wheatear
