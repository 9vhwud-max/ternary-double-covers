import Ternary.PloverBlock

/-! Sampling the axes without a cardinality assumption. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

/-- Weights r for membership and t for exclusion. Only lists with distinct
entries are used in the sampling argument. -/
def draw (r t : Nat) : List (Fin d) → (List (Fin d) → Nat) → Nat
  | [], f => f []
  | i::l, f => t*draw r t l f + r*draw r t l (fun I => f (i::I))

theorem draw_le (r t : Nat) (hd : J.Nodup) {f g : List (Fin d) → Nat}
    (h : ∀ I, I ⊆ J → I.Nodup → f I ≤ g I) :
    draw r t J f ≤ draw r t J g := by
  induction J generalizing f g with
  | nil => exact h [] (fun _ h => h) hd
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    rw [draw,draw]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (ih hl ?_)) (Nat.mul_le_mul_left _ (ih hl ?_))
    · exact fun I hs hn => h I (fun _ hx => List.mem_cons_of_mem _ (hs hx)) hn
    · intro I hs hn
      apply h
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs hj)
      · exact List.nodup_cons.mpr ⟨fun x => hi (hs x),hn⟩

theorem draw_eq (r t : Nat) (hd : J.Nodup) {f g : List (Fin d) → Nat}
    (h : ∀ I, I ⊆ J → I.Nodup → f I = g I) :
    draw r t J f = draw r t J g :=
  Nat.le_antisymm (draw_le r t hd (fun i hs hn => Nat.le_of_eq (h i hs hn)))
    (draw_le r t hd (fun i hs hn => Nat.le_of_eq (h i hs hn).symm))

variable (r t : Nat) (J : List (Fin d))
theorem draw_plus (f g : List (Fin d) → Nat) :
    draw r t J (fun I => f I + g I) = draw r t J f + draw r t J g := by
  induction J generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [draw,draw,draw,ih,
      ih (fun I => f (i::I)) (fun I => g (i::I))]
    grind

theorem draw_mul (k : Nat) (f : List (Fin d) → Nat) :
    draw r t J (fun I => k*f I) = k*draw r t J f := by
  induction J generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [draw,draw,ih,ih (fun I => f (i::I))]
    grind

theorem draw_const (k : Nat) : draw r t J (fun _ => k) = (r+t)^J.length*k := by
  induction J with
  | nil => simp [draw]
  | cons i l ih => rw [draw,ih,List.length_cons,Nat.pow_succ]; grind

theorem draw_power (k : Nat) : draw r t J (fun I => k^I.length) = (k*r+t)^J.length := by
  induction J with
  | nil => simp [draw]
  | cons i l ih =>
    have hs (I : List (Fin d)) : k^(i::I).length = k*k^I.length := by
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    rw [draw,funext hs,draw_mul,ih,List.length_cons,Nat.pow_succ]
    grind

theorem draw_total {α : Type} (xs : List α) (f : List (Fin d) → α → Nat) :
    draw r t J (fun I => total xs (f I)) =
      total xs (fun x => draw r t J (fun I => f I x)) := by
  induction xs with
  | nil => simp [draw_const]
  | cons y l ih => simp only [total_cons,draw_plus,ih]

theorem draw_census (P Q : Nat) (f : List (Fin d) → Weight d) :
    draw r t J (fun I => census P Q (f I)) =
      census P Q (fun v => draw r t J (fun I => f I v)) := by
  induction J generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [draw,ih,ih (fun I => f (i::I)),←census_mul,←census_mul,←census_add]
    rfl

theorem draw_linear (f : Fin d → Nat) :
    (r+t)*draw r t J (fun I => total I f) = r*(r+t)^J.length*total J f := by
  induction J with
  | nil => simp [draw]
  | cons i l ih =>
    simp only [draw,total_cons,draw_plus,draw_const,List.length_cons,Nat.pow_succ]
    have hx := congrArg (fun x => (r+t)*x) ih
    grind

end Ternary.Plover
