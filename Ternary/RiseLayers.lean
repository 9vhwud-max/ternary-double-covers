import Ternary.CrossIndex

/-! Restrict the additional gain to selected layers. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}

private theorem units_eq (L : List (Box d)) (x : Window d) (f : Box d → Nat) :
    total (units L x) f = total L (fun b => oddHit x b * f b) := by
  rw [Cross.marks]
  induction L with
  | nil => rfl
  | cons b t ih =>
    have q : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
    unfold atPoint at *
    rcases q with q|q <;> simp [total_cons,q,ih]

private theorem zero_pair (i : Fin d) (a : axis x i = none) :
    Boost.hits L i x = 0 := by
  have u : Boost.hits L i x ≤ total L (fun _ => 0) := by
    apply total_le; intro b _
    have v : vol x b = 1 ∨ oddHit x b = 0 := by
      by_cases h : oddHit x b = 0
      · exact .inr h
      have o : b ∈ atPoint [b] x := Carrier.marked.mpr ⟨by simp,by unfold oddHit at *; omega⟩
      rw [←Cross.marks] at o
      exact .inl (of_decide_eq_true (List.mem_filter.mp o).2)
    rcases v with e|e
    · have := vol_compatible e i
      rw [a] at this
      cases g : axis b i with
      | one v => simp [isPair]
      | omitOne v =>
        have k : overlap none (.omitOne v) = 2 := by clear g; revert v; decide
        rw [g,k] at this; contradiction
    simp [Boost.low,e]
  rw [total_const] at u; omega

private theorem collect (F : Nat → Nat) (L : List (Box d)) :
    census 1 1 (fun x => F (stars x) * received (Boost.hits L) x) =
      census 1 1 (fun x => F (stars x+1) * sumI (fun i => Boost.hits L i x)) := by
  have q (i : Fin d) :
      census 1 1 (fun x => F (stars x) * (if axis x i = none then
        sum3 (fun v => Boost.hits L i (child x i v)) else 0)) =
      census 1 1 (fun x => F (stars x+1) * Boost.hits L i x) := by
    have t := transport 1 1 i (fun x => F (stars x+1) * Boost.hits L i x)
    simp only [Nat.one_mul] at t
    refine Eq.trans ?_ (t.trans ?_)
    · apply congrArg (census 1 1); funext x
      by_cases a : axis x i = none
      · simp [a,stars_child x i a,sum3,Nat.mul_add]
      simp [a]
    apply congrArg (census 1 1); funext x; split
    · next a => rw [zero_pair i a,Nat.mul_zero]
    rfl
  have t := congrArg sumI (funext q)
  rw [←census_sumI,←census_sumI] at t
  simp only [sumI_mul] at t
  exact t

def tariff (F : Nat → Nat) (k t : Nat) :=
  if k ≤ 3 then 3*F t + F (t+1)*k else 0

theorem layers (L : List (Box d)) (F : Nat → Nat) (h : ∀ t, F t ≤ 1) :
    total L (fun b => 2 ^ pairs b * costWeight (d - pairs b) (tariff F (pairs b)) 0) ≤
      Boost.gain L + 6 * allWeight d F 0 := by
  have a (x : Window d) : F (stars x) * (3 * light L x + received (Boost.hits L) x) ≤
      bonus L x + 6 * F (stars x) := by
    rcases (show F (stars x) = 0 ∨ F (stars x) = 1 by have := h (stars x); omega) with u|u <;>
      rw [u] <;> unfold bonus <;> omega
  have v := census_mono 1 1 a
  simp only [Nat.mul_add,census_add,census_mul,layer_total] at v
  rw [collect,←census_add] at v
  rw [←layer_units]
  refine Nat.le_trans ?_ v
  apply census_mono; intro x
  rw [units_eq]
  unfold light Boost.hits
  rw [sumI_swap]
  simp only [sumI_mul,sumI_pairs,←total_scale,←total_plus]
  apply total_le; intro b m
  by_cases e : pairs b ≤ 3
  · simp only [e,tariff,Boost.low,ite_true,Nat.mul_add]
    apply Nat.le_of_eq; ac_rfl
  simp [e,tariff]

end Ternary.Active.Refine.Foot.Offset.Free.Rise
