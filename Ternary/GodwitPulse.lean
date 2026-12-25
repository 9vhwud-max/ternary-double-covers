import Ternary.GodwitMass

/-! Joint activity and thin directions of a triple of mass five. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def on (n : Nat) := if 0<n then 1 else 0

theorem on_bit (x : Nat) : on x≤1 := by unfold on; split <;> omega

def pulse (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :=
  on (area L F i j)+on (area L F i k)+on (area L F j k)

theorem Sheet.capacity (H : Sheet L F i j k) :
    pulse L F i j k + 2 ≤ total L F ∨ pulse L F i j k=0 := by
  have x : 0<area L F i j → 0<area L F i k → 4 ≤ total L F := by
    intro p q
    obtain ⟨v,h⟩ := H.cross p q
    exact Nat.le_trans h (freq_sub L F i v)
  have y : 0<area L F i j → 0<area L F j k → 4 ≤ total L F := by
    intro p q; rw [area_flip] at p
    obtain ⟨v,h⟩ := H.swap.cross p q
    exact Nat.le_trans h (freq_sub L F j v)
  have z : 0<area L F i k → 0<area L F j k → 4 ≤ total L F := by
    intro p q; rw [area_flip] at p q
    obtain ⟨v,h⟩ := H.flip.swap.cross p q
    exact Nat.le_trans h (freq_sub L F k v)
  have g : 0<area L F i j → 0<area L F i k → 0<area L F j k → 5 ≤ total L F := by
    intro p q r
    obtain ⟨v,h⟩ := H.cross p q
    have := H.spread r v
    omega
  have := H.unit; have := H.flip.unit; have := H.roll.unit
  unfold pulse on; split <;> split <;> split <;> omega

structure FiveWay (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d)
    : Prop extends Sheet L F i j k where
  size : total L F = 5
  ij : 0 < area L F i j
  ik : 0 < area L F i k
  jk : 0 < area L F j k

theorem FiveWay.swap (H : FiveWay L F i j k) : FiveWay L F j i k :=
  ⟨H.toSheet.swap,H.size,by rw [area_flip]; exact H.ij,H.jk,H.ik⟩

theorem FiveWay.flip (H : FiveWay L F i j k) : FiveWay L F i k j :=
  ⟨H.toSheet.flip,H.size,H.ik,H.ij,by rw [area_flip]; exact H.jk⟩

theorem FiveWay.roll (H : FiveWay L F i j k) : FiveWay L F j k i := H.swap.flip

theorem FiveWay.four (H : FiveWay L F i j k) : area L F i j = 4 := by
  have := H.ij; have := H.size; have := H.toSheet.scores; have := H.toSheet.six
  omega

theorem FiveWay.range (H : FiveWay L F i j k) (v : Z) :
    2≤freqAt L F i v ∧ freqAt L F i v≤4 := by
  obtain ⟨p,q,x,y,z⟩ := other v
  have t := mass_at L F i 1 H.a
  rw [perm3 _ x y z,H.size] at t
  have g := H.toSheet.spread H.jk
  have := g p; have := g q; have := g v; have := H.size; omega

def thin (L : List (Box d)) (F : Box d → Nat) (i : Fin d) :=
  ∃ v, freqAt L F i v=2

theorem FiveWay.thin_pair (H : FiveWay L F i j k) : thin L F i ∨ thin L F j := by
  by_cases t : thin L F j
  · exact Or.inr t
  have s (v) : 3≤freqAt L F j v := by
    have := H.swap.range v
    have y : freqAt L F j v ≠ 2 := fun p => t ⟨v,p⟩
    omega
  have h (v) : 2+dots2 L F i j v ≤ freqAt L F i v := by
    have := H.range v; have := H.b.two L i v
    have := H.toSheet.premium (v:=v) (m:=Nat.le_of_eq H.size) (s:=s)
    omega
  have := h 0; have := h 1; have := h 2
  have := H.four
  have := mass_at L F i 1 H.a
  have := H.size
  left
  by_cases x : freqAt L F i 0=2
  · exact ⟨0,x⟩
  by_cases y : freqAt L F i 1=2
  · exact ⟨1,y⟩
  have := H.b.two L i 0; have := H.b.two L i 1
  exact ⟨2,by simp only [area,sum3] at *; omega⟩

end Ternary.Godwit
