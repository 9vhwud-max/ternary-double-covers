import Ternary.KiteCode

namespace Ternary.Kite
open Active Active.Refine Lower Chart SupportCode Beacon DawnMix
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2700000
variable {d : Nat} {α : Type} {L : List α}

private def bins (v : α → Fin 3) (L : List α) (i : Fin 3) :=
  L.filter fun b => v b == i

private theorem split3 (v : α → Fin 3) (L : List α) :
    (bins v L 0).length + (bins v L 1).length + (bins v L 2).length = L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold bins at *
    rcases (show v b = 0 ∨ v b = 1 ∨ v b = 2 by omega) with e|e|e <;>
      simp [e] <;> omega

/-- Shorten on a common digit. Only three choices occur per marked
column, even though the ambient alphabet of sides has size six. -/
theorem shortened {r a : Nat} (n : L.Nodup) (B : α → Box d) (x : Window d)
    (p : ∀ b ∈ L, oddHit x (B b) = 1)
    (gap : ∀ b ∈ L, ∀ c ∈ L, b ≠ c → r ≤ dist (B b) (B c))
    (t : a ≤ d) (u : 2*(d-a) < 3*r) :
    L.length ≤ 3^a*(3*r) := by
  induction a generalizing α d with
  | zero =>
    have z := plotkin n B x p gap
    have := Nat.mul_le_mul_right L.length (show 2*d+1 ≤ 3*r by omega)
    simp only [Nat.pow_zero,Nat.one_mul]
    grind
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      have m (b) (h : b ∈ L) :
          overlap x.1 (B b).1%2=1 ∧ oddHit x.2 (B b).2=1 := by
        have e := p b h
        unfold oddHit at *
        rw [vol,Nat.mul_mod] at e
        by_cases w : overlap x.1 (B b).1%2=0
        · rw [w,Nat.zero_mul] at e;contradiction
        rw [show overlap x.1 (B b).1%2=1 by omega,Nat.one_mul] at e
        omega
      let v := fun b => color (B b).1
      have h (i : Fin 3) : (bins v L i).length ≤ 3^a*(3*r) := by
        have e (b) (m : b ∈ bins v L i) : b ∈ L ∧ v b = i := by simpa [bins] using m
        refine ih (L:=bins v L i) (n.filter _) (fun b => (B b).2) x.2
          (fun b h => (m b (e b h).1).2) ?_ (by omega) (by omega)
        intro b hb c hc ne
        obtain ⟨tb,fb⟩ := e b hb
        obtain ⟨tc,fc⟩ := e c hc
        have z := gap b tb c tc ne
        change r ≤ (if (B b).1=(B c).1 then 0 else 1) + dist (B b).2 (B c).2 at z
        rw [different x.1 _ _ (m b tb).1 (m c tc).1,ite_eq_left (fb.trans fc.symm),Nat.zero_add] at z
        exact z
      have := h 0;have := h 1;have := h 2
      have := split3 v L
      rw [Nat.pow_succ,Nat.mul_right_comm (3^a)]
      omega

private theorem censusEntry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    have cs : ∀ a : Cut, a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 := by
      intro a; cases a with
      | none => exact .inl rfl
      | some v => simp; omega
    rcases cs u with rfl|rfl|rfl|rfl <;> omega

theorem common {b c : Box d} {x : Window d} (u : oddHit x b = 1)
    (v : oddHit x c = 1) : 0 < jointSize b c := by
  have z := censusEntry (fun y => oddHit y b*oddHit y c) x
  rw [u,v] at z
  exact Nat.lt_of_lt_of_le (by decide) z

end Ternary.Kite
