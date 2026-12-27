import Ternary.VireoAssign

namespace Ternary.Vireo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {f h g : Weight d}

/-! Largest pair distance, not a random pair. -/

section
def peak {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (f x) (peak f xs)

theorem peak_le {α : Type} (f : α → Nat) (xs : List α) (t : Nat) :
    peak f xs ≤ t ↔ ∀ x ∈ xs, f x ≤ t := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,Nat.max_le,ih]

theorem peak_some {α : Type} (f : α → Nat) (xs : List α) (hp : 0<peak f xs) :
    ∃ x∈xs, peak f xs=f x := by
  induction xs with
  | nil => simp [peak] at hp
  | cons x xs ih =>
    rw [peak] at hp ⊢
    rcases Nat.le_total (peak f xs) (f x) with h|h
    · exact ⟨x,List.mem_cons_self,Nat.max_eq_left h⟩
    rw [Nat.max_eq_right h] at hp ⊢
    obtain ⟨y,hy,he⟩ := ih hp
    exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

def diameter (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  peak (fun b => peak (distance J b) (units L v)) (units L v)

theorem diameter_le : diameter L J v ≤ t ↔
    ∀ b∈units L v, ∀ e∈units L v, distance J b e ≤ t := by
  simp only [diameter,peak_le]

theorem farthest (ht : 0<diameter L J v) :
    ∃ b∈units L v, ∃ e∈units L v, diameter L J v=distance J b e := by
  unfold diameter at ht ⊢
  obtain ⟨b,hb,he⟩ := peak_some _ _ ht
  rw [he] at ht
  obtain ⟨e,hm,hg⟩ := peak_some _ _ ht
  exact ⟨b,hb,e,hm,he.trans hg⟩

def premium (a : Nat) (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  excess a J.length (diameter L J v)

theorem diameter_bill (P Q : Nat) (ha : 1≤a) (hu : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) :
    panel P Q I c (premium a L J) ≤ scale a * panel P Q I c (countAt L) := by
  apply maximum_bill P Q ha hu hj hn (scale_pos ha)
  intro v hv
  have ht : 0<diameter L J v := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [premium,excess,h] at hv
  obtain ⟨b,hb,e,he,ht⟩ := farthest ht
  obtain ⟨s,hu,hh⟩ := gain_value a b e J
  refine ⟨b,(List.mem_filter.mp hb).1,of_decide_eq_true (List.mem_filter.mp hb).2,e,he,?_⟩
  unfold premium
  rw [ht,hu,hh]
  exact tangent a s _
end

end Ternary.Vireo
