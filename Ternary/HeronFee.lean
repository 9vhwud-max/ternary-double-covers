import Ternary.HeronScale

/-! A blocked choice can be counted after deleting its own direction. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
private theorem fee_cons {i : Fin d} (hi : i∉I) (x : Fin d → Nat) (f : List (Fin d) → Nat) :
    fee x f (i::I) = x i*f I + fee x (fun l => f (i::l)) I := by
  unfold fee
  rw [total_cons,List.erase_cons_head]
  apply congrArg
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have he : i≠j := by intro h; exact hi (h.symm ▸ hj)
  rw [List.erase_cons_tail (by simpa using he)]


theorem pick_fee (r : Nat) (hd : J.Nodup) (x : Fin d → Nat)
    (f : List (Fin d) → Nat) :
    pick (r+1) J (fee x f) ≤ total J x * pick r J f := by
  induction J generalizing r f with
  | nil => simp [pick]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    have he (s : Nat) : pick s l (fun I => fee x f (i::I)) =
        x i * pick s l f + pick s l (fee x (fun I => f (i::I))) := by
      rw [←pick_mul,←pick_plus]
      apply pick_eq s hl
      exact fun I hs _ _ => fee_cons (fun hx => hi (hs hx)) x f
    rw [pick,he,total_cons]
    have ha := ih r hl f
    cases r with
    | zero =>
      simp only [pick,fee,total_nil] at ha ⊢
      grind
    | succ r =>
      have hb := ih r hl (fun I => f (i::I))
      rw [pick]
      grind

theorem picked_failures (h : Double L) {r : Nat} (hd : 2*r+1 ≤ d) :
    pick (r+1) (axes d) (fun I => census 1 1 (fails L I)) ≤
      ways r (d-1)*2^r*census 1 1 (countAt L) := by
  have hs (v : Window d) :
      pick (r+1) (axes d) (fun I => fails L I v) ≤ pick r (axes d) (fun I => busy L I v) := by
    have ht := pick_fee r (no_repeat d) (ask L v) (fun I => busy L I v)
    rw [sums] at ht
    have hp := Nat.mul_le_mul_right (pick r (axes d) (fun I => busy L I v)) (capacity L v)
    rw [Nat.one_mul] at hp
    exact Nat.le_trans ht hp
  have ha := census_mono 1 1 hs
  rw [←pick_census _ _ (fails L),←pick_census _ _ (busy L)] at ha
  apply Nat.le_trans ha
  have hh := pick_le r (no_repeat d) (f:=fun I => 2*census 1 1 (busy L I))
    (g:=fun _ => 2^r*census 1 1 (countAt L)) (fun I _ _ ht => by rw [←ht]; exact busy_mass h I)
  rw [pick_mul,pick_const,axes_size] at hh
  have := Nat.mul_le_mul_right (2^r*census 1 1 (countAt L)) (twice_ways hd)
  grind

end Ternary.Heron
