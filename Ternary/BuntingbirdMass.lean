import Ternary.RedpollfinchPrice

/-! Width constraints when at least two full boxes are present. -/
namespace Ternary.Buntingbird
open Lower Chart
set_option maxHeartbeats 5600000
set_option maxRecDepth 5606

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch

theorem triple (f : Fin 3 → Nat) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    sumI f=f i+f j+f k := by
  have t : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
      i=0 ∧ j=1 ∧ k=2 ∨ i=0 ∧ j=2 ∧ k=1 ∨
      i=1 ∧ j=0 ∧ k=2 ∨ i=1 ∧ j=2 ∧ k=0 ∨
      i=2 ∧ j=0 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=0 := by decide +kernel
  change f 0+(f 1+(f 2+0))=_
  rcases t i j k ij ik jk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem companions (i : Fin 3) : ∃ j k, i≠j ∧ i≠k ∧ j≠k := by
  exact (by decide +kernel : ∀ i : Fin 3, ∃ j k, i≠j ∧ i≠k ∧ j≠k) i

theorem middle_mass {L : List (Box 3)} (h : StarLit L) (m : L.length=11)
    (a : 0<C L 0) (t : 2≤C L 3) :
    C L 0=2 ∧ C L 1≤4 ∧ C L 1≤C L 3 ∧
      sumI (width L)+C L 1=51+C L 3 := by
  have e := point_even h
  have u := first_three h
  have v := last_three h
  have r := count_three L
  have s := widths_three L
  have l := sumI_mono (wide h (by omega : 0<C L 3))
  rw [uniform_sum] at l
  have p : C L 0=2 := by
    by_cases q : ∀ i, 18≤width L i
    · have z := sumI_mono q
      rw [uniform_sum] at z
      omega
    obtain ⟨i,g⟩ := Classical.not_forall.mp q
    have y := wide h (by omega) i
    have z := thin_pair h m (i:=i) (by omega)
    omega
  omega

end Ternary.Buntingbird
