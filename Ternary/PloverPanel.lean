import Ternary.PloverTangent

/-! Window panels and their weighted box incidences. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

abbrev Weight (d : Nat) := Window d → Nat

def shares (I : List (Fin d)) (c v : Window d) : Prop :=
  ∀ i, i ∉ I → axis v i = axis c i

theorem same (I : List (Fin d)) (c : Window d) : shares I c c := fun _ _ => rfl

theorem shares.symm {v : Window d} (h : shares I c v) : shares I v c :=
  fun i hi => (h i hi).symm

theorem shares.trans {v w : Window d} (h : shares I c v) (g : shares I v w) :
    shares I c w := fun i hi => (g i hi).trans (h i hi)

theorem shares.update {v : Window d} (h : shares I c v) {i : Fin d} (hi : i ∈ I) (z : Cut) :
    shares I c (put v i z) := by
  intro j hj
  rw [axis_put_other _ i j _ (by intro e; exact hj (e ▸ hi)), h j hj]

theorem shares.flip_at {v : Window d} (h : shares I c v) (b : Box d) {i : Fin d} (hi : i ∈ I) :
    shares I c (flip b v i) := h.update hi _

noncomputable def gate (I : List (Fin d)) (c v : Window d) : Nat := by
  classical
  exact if shares I c v then 1 else 0

theorem gate_invariant {x y : Window d} (h : shares I x y) (c : Window d) :
    gate I c y = gate I c x := by
  classical
  have iff : shares I c y ↔ shares I c x := ⟨fun a => a.trans h.symm,fun a => a.trans h⟩
  simp [gate,iff]

theorem gate_flip (c : Window d) (b : Box d) {i : Fin d} (hi : i ∈ I) (v : Window d) :
    gate I c (flip b v i) = gate I c v :=
  gate_invariant ((same I v).flip_at b hi) c

def mark (b : Box d) (v : Window d) := if vol v b = 1 then 1 else 0
def countAt (L : List (Box d)) (v : Window d) := (units L v).length

theorem count_marks (L : List (Box d)) (v : Window d) : total L (fun b => mark b v) = countAt L v := by
  unfold mark countAt units
  induction L with
  | nil => rfl
  | cons b l ih => by_cases hv : vol v b = 1 <;> simp [total_cons,hv,ih,Nat.add_comm]

noncomputable def panel (P Q : Nat) (I : List (Fin d)) (c : Window d) (f : Weight d) :=
  census P Q (fun v => gate I c v * f v)
noncomputable def onBox (P Q : Nat) (I : List (Fin d)) (c : Window d) (b : Box d) (f : Weight d) :=
  walk P Q b (fun v => gate I c v * f v)

def Uniform (L : List (Box d)) (I : List (Fin d)) (c : Window d) (J : List (Fin d)) :=
  ∀ v, shares I c v → ∀ b ∈ units L v, ∀ i ∈ J, isPair (axis b i) = 1

end Ternary.Plover
