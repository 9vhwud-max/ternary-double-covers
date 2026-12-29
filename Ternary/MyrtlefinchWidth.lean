import Ternary.LeaftosserReply

/-! The population of a free set and its true bits under a flip. -/
namespace Ternary.Myrtlefinch
open Lower Chart
set_option maxHeartbeats 5020000
set_option maxRecDepth 5026

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser

noncomputable def spanD (D : Fan d) := sumI (fun i => if D i then 1 else 0)
noncomputable def litD (D : Fan d) (m : Word Bool d) :=
  sumI (fun i => if D i ∧ axis m i = true then 1 else 0)

theorem span_cons (D : Fan (d+1)) :
    spanD D = (if D 0 then 1 else 0) + spanD (fun i : Fin d => D i.succ) := by
  rw [spanD,sumI]
  rfl

theorem lit_cons (D : Fan (d+1)) (m : Word Bool (d+1)) :
    litD D m = (if D 0 ∧ m.1 = true then 1 else 0) +
      litD (fun i : Fin d => D i.succ) m.2 := by
  rw [litD,sumI]
  rfl

theorem lit_cap (D : Fan d) (m : Word Bool d) : litD D m ≤ spanD D := by
  apply sumI_mono
  intro i
  split <;> split <;> simp_all

theorem width_free (r : Point d) (a : Box d) :
    spanD (Free r a) = Root.agreement r a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [span_cons,Root.agreement]
    have ht : spanD (fun i : Fin d => Free r a i.succ) = Root.agreement r.2 a.2 :=
      ih r.2 a.2
    rw [ht]
    have he : Free r a 0 ↔ a.1 = .one r.1 := Iff.rfl
    simp only [he]
    split <;> omega

theorem lit_toggle (hi : D i) (m : Word Bool d) :
    (axis m i = false → litD D (other m i) = litD D m + 1) ∧
    (axis m i = true → litD D (other m i) + 1 = litD D m) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [lit_cons,lit_cons]
      change (m.1 = false → (if D 0 ∧ (!m.1) = true then 1 else 0) + litD (fun i : Fin d => D i.succ) m.2 = _) ∧
        (m.1 = true → (if D 0 ∧ (!m.1) = true then 1 else 0) + litD (fun i : Fin d => D i.succ) m.2 + 1 = _)
      cases e : m.1 <;> simp [hi] <;> omega
    | succ j =>
      have ht := ih (D:=fun t : Fin d => D t.succ) (i:=j) hi m.2
      rw [lit_cons,lit_cons]
      change (axis m.2 j = false → (if D 0 ∧ m.1 = true then 1 else 0) +
          litD (fun i : Fin d => D i.succ) (other m.2 j) = _) ∧
        (axis m.2 j = true → (if D 0 ∧ m.1 = true then 1 else 0) +
          litD (fun i : Fin d => D i.succ) (other m.2 j) + 1 = _)
      exact ⟨fun h => by rw [ht.1 h,Nat.add_assoc],
        fun h => by rw [Nat.add_assoc,ht.2 h]⟩

end Ternary.Myrtlefinch
