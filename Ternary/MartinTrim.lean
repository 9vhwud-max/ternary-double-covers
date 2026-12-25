import Ternary.MartinBound

/-! For an isolated centre retain all the debits but none of the centre strips. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
open Skylark

theorem due_trim (g : ∀ i, Xij L s i=0) : trim L s (due L) = due L := by
  funext i j k
  have h (x) : Xij L x s=0 := (Xij_symm _ _ _).trans (g x)
  unfold trim; split
  · next p =>
    rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [due,g,h,(charge_zero _).2.1,(charge_zero _).1]
  rfl

theorem no_unit (H : Hub L s o) (g : ∀ i, Xij L s i=0) (i j : Fin d) : Xij L i j ≠ 1 := by
  intro x
  rcases Nuthatch.unit_centre H x with e|e
  · rw [e,g] at x; omega
  rw [e,Xij_symm,g] at x; omega

theorem no_credit (H : Hub L s o) (g : ∀ i, Xij L s i=0) (i j k : Fin d) :
    credit L i j k=0 := by simp [credit,offset,unit,no_unit H g i j]

theorem trimmed (H : Hub L s o) (g : ∀ i, Xij L s i=0) :
    5*sumT (trim L s (net L s o))+10*sumT (due L) ≤
      5*sumT (trim L s (reserveAt L))+4*sumT (Nuthatch.premium L s) := by
  have b (i j k : Fin d) :
      5*Six (trim L s (net L s o)) i j k+10*Six (trim L s (due L)) i j k ≤
        5*Six (trim L s (reserveAt L)) i j k + 24*Nuthatch.premium L s i j k := by
    rw [six_trim,six_trim,six_trim]
    unfold trim Nuthatch.premium
    split
    · simp
    have p := bill H i j k
    have z : Six (credit L) i j k = 0 := by simp [Six,no_credit H g]
    unfold Bill at p; rw [z] at p; omega
  have t := monoT (F:=fun i j k => 5*Six (trim L s (net L s o)) i j k+
      10*Six (trim L s (due L)) i j k)
    (G:=fun i j k => 5*Six (trim L s (reserveAt L)) i j k+
      24*Nuthatch.premium L s i j k) b
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    six_total,six_total,six_total,due_trim g] at t
  omega

end Ternary.Martin
