import Ternary.FrontLines

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

def step (t : Nat) := if t = 4 then 3 else if t = 5 then 2 else 0
def rise (t : Nat) := if t = 4 then 3 else if t = 5 then 6 else 0
def harm (t : Nat) := if t = 1 then 456 else 12*(60/t)

def Three (p q v : Nat) :=
  let a := tariff p + tariff q + tariff v
  let b := base p + base q + base v
  let c := harm p + harm q + harm v
  let y := step p + step q + step v
  let z := rise p + rise q + rise v
  let j := 60/p + 60/q + 60/v
  (p+q+v ≤ 12 → 18 ≤ a) ∧
  (p+q+v ≤ 11 →
      24 ≤ a ∧ 600 ≤ c ∧
      (258 ≤ b → 36 ≤ a ∧ 840 ≤ c) ∧
      (a < 36 → (36 ≤ a+y ∨ pattern p q v) ∧ 36 ≤ a+y+6 ∧ 36 ≤ a+y+z) ∧
      11*840 ≤ 11*c + 24*(60+j) ∧
      (a < 36 → 2 ≤ p ∧ 4 ≤ v))

set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 1800000 in
private theorem test : ∀ p q v : Fin 5,
    p ≤ q → q ≤ v → Three (p.val+1) (q.val+1) (v.val+1) := by
  simp only [Three,pattern]; decide +kernel

theorem table {p q v : Nat} (l : 1 ≤ p) (a : p ≤ q) (b : q ≤ v) (u : v ≤ 5) :
    Three p q v := by
  have h := test ⟨p-1,by omega⟩ ⟨q-1,by omega⟩ ⟨v-1,by omega⟩
    (by change p-1 ≤ q-1;omega) (by change q-1 ≤ v-1;omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.sub_add_cancel (by omega : 1 ≤ q),
    Nat.sub_add_cancel (by omega : 1 ≤ v)] using h

theorem floor (t : Nat) (z : 1 ≤ t) (u : t ≤ 5) : 4 ≤ tariff t ∧ 144 ≤ harm t := by
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> decide

open scoped Classical

def Gold (L : List (Box d)) (i : Fin d) (x : Window d) :=
  Red L i x ∧ ∃ u, pure L i (put x i u)

theorem gold_fixed (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Gold L i (put x i u) ↔ Gold L i x := by
  simp only [Gold,red_fixed,put_twice]

noncomputable def rich (L : List (Box d)) (x : Window d) :=
  sumI (fun i => if Gold L i x then 1 else 0)

theorem subset (L : List (Box d)) (x : Window d) : rich L x ≤ degree L x := by
  apply sumI_mono;intro i;split
  · rename_i e; rw [ite_eq_left e.1]; decide
  exact Nat.zero_le _

end Ternary.Active.Refine.Foot.Offset.Front
