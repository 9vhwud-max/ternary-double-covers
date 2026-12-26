import Ternary.PloverBudget

/-! Reassemble equal-weight root panels by exchanging the two finite sums. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

theorem shares.restrict {v : Window d} (h : shares I c v) (hj : I ⊆ J) : shares J c v :=
  fun k hk => h k (fun hi => hk (hj hi))

theorem shares.fixed {v : Window d} (h : shares [] c v) : v = c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hf : v.1 = c.1 := h 0 (by simp)
    have ht : v.2 = c.2 := ih (fun i _ => h i.succ (by simp))
    exact Prod.ext hf ht

theorem add_axis {v : Window d} {i : Fin d} (hi : i ∉ I) (z : Cut) :
    shares I c (put v i z) ↔ shares (i::I) c v ∧ axis c i=z := by
  constructor
  · intro h
    constructor
    · intro j hj
      have h0 : i ≠ j := by intro e; exact hj (e ▸ List.mem_cons_self)
      have hh := h j (fun hx => hj (List.mem_cons_of_mem _ hx))
      rwa [axis_put_other _ _ _ _ h0] at hh
    · rw [←h i hi,axis_put_self]
  · rintro ⟨h,ha⟩ j hj
    by_cases he : i=j
    · subst j; rw [axis_put_self,ha]
    rw [axis_put_other _ _ _ _ he]
    exact h j (by simp [hj,Ne.symm he])

private theorem four_options (i : Fin d) (c : Window d) :
    axis c i=none ∨ axis c i=some 0 ∨ axis c i=some 1 ∨ axis c i=some 2 := by
  cases axis c i with
  | none => simp
  | some x =>
    have : x=0 ∨ x=1 ∨ x=2 := by omega
    simpa using this

theorem gate_step {i : Fin d} (hi : i ∉ I) (c v : Window d) :
    gate (i::I) c v = gate I c (put v i none) +
      (gate I c (put v i (some 0)) + gate I c (put v i (some 1)) + gate I c (put v i (some 2))) := by
  classical
  rcases four_options i c with h|h|h|h <;>
    simp [gate,add_axis hi,h]

private theorem gate_head {n : Nat} (a x : Cut) (v w : Window n) :
    gate (d:=n+1) [] (a,w) (x,v) = if x=a then gate [] w v else 0 := by
  classical
  have he : shares (d:=n+1) [] (a,w) (x,v) ↔ x=a ∧ shares [] w v := by
    constructor
    · intro h; exact ⟨h 0 (by simp),fun i _ => h i.succ (by simp)⟩
    · rintro ⟨hx,ht⟩ j _
      cases j using Fin.cases with
      | zero => exact hx
      | succ k => exact ht k (by simp)
  unfold gate
  rw [he]
  by_cases hx : x=a <;> simp [hx]

private theorem one (v : Window d) :
    census 1 1 (fun c => gate [] c v) = 1 := by
  classical
  induction d with
  | zero =>
    cases v
    simp only [census,gate]
    exact ite_eq_left (same (d:=0) [] ())
  | succ n ih =>
    have he := four_options 0 v
    rcases v with ⟨x,t⟩
    change x=none ∨ x=some 0 ∨ x=some 1 ∨ x=some 2 at he
    rw [census]
    apply Eq.trans _ (ih t)
    apply congrArg; funext w
    rcases he with rfl|rfl|rfl|rfl <;> simp [gate_head]

theorem gate_count (hn : I.Nodup) (v : Window d) :
    census 1 1 (fun c => gate I c v) = 4^I.length := by
  induction I generalizing v with
  | nil => exact one v
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    simp only [gate_step hi,census_add,ih hl,List.length_cons,Nat.pow_succ]
    omega

theorem exchange {m : Nat} (P Q R S : Nat) (f : Window m → Window d → Nat) :
    census P Q (fun c => census R S (f c)) =
    census R S (fun v => census P Q (fun c => f c v)) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simpa only [census,census_add,census_mul] using ih (fun c v =>
      P*f (none,c) v + Q*(f (some 0,c) v+f (some 1,c) v+f (some 2,c) v))

theorem panels (P Q : Nat) (hn : I.Nodup) (f : Weight d) :
    census 1 1 (fun c => panel P Q I c f) = 4^I.length*census P Q f := by
  unfold panel
  rw [exchange 1 1 P Q (fun c v => gate I c v * f v),←census_mul]
  apply congrArg; funext v
  rw [show (fun c => gate I c v*f v) = fun c => f v*gate I c v from funext (fun _ => Nat.mul_comm _ _),
    census_mul,gate_count hn,Nat.mul_comm]

end Ternary.Plover
