import Ternary.TapaculoIntercept

/-! A signed row either vanishes on the canonical rectangle or occupies all of it. -/
namespace Ternary.Tapaculo
open Lower Chart
set_option maxHeartbeats 3210000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
open Seabird Piculet
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
def Mark (r : Row (Fin n)) := ∃ i, r i=0
def Clean (R : List (Row (Fin n))) := ∀ r∈R, Mark r
def baseBox (n : Nat) : Fin n → Fin 3 := fun _ => 0

theorem off (s : unitBox (baseBox n) X=1) {v : Cut} (m : (i,v)∈X) :
    v≠none ∧ v≠some 0 := by
  rw [Fieldfare.perm _ (List.perm_cons_erase m),unitBox,Fieldfare.flag,baseBox] at s
  split at s
  · simp at s
  next h => exact not_or.mp h

theorem absent (s : Valid X) (l : X.length=n)
    (w : unitBox (baseBox n) X=1) (b : Mark r) : term r X=0 := by
  obtain ⟨i,z⟩ := b
  obtain ⟨u,m⟩ := complete s l i
  have h := off w m
  exact vanishes r m (by simp [z,factor,h.1,h.2])

theorem present (w : unitBox (baseBox n) X=1) (b : ¬Mark r) : term r X=1 := by
  induction X with
  | nil => rfl
  | cons t Y ih =>
    obtain ⟨i,u⟩ := t
    have y := off w List.mem_cons_self
    have h : r i≠0 := fun z => b ⟨i,z⟩
    have m : factor (r i) u=1 := by
      simp [factor,h,y.1,y.2]
    rw [term,m,Int.one_mul]
    apply ih
    rw [unitBox,Fieldfare.flag] at w
    split at w
    · simp at w
    simpa using w

theorem flat (c : R.Pairwise Clash) (z : Clean R) :
    Flat (Oropendola.price R) (baseBox n) := by
  intro X s l y
  have m := Guira.leaf c s l
  rw [zero_score (fun r a => absent s l y (z r a))] at m
  omega

end Ternary.Tapaculo
