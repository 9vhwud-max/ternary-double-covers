import Ternary.HeronBusy

/-! Sampling exactly r axes as increasing sublists. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

/-- The two arguments are the sample size and the number of available axes. -/
def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | r+1, n+1 => ways (r+1) n + ways r n

def pick : Nat → List (Fin d) → (List (Fin d) → Nat) → Nat
  | 0, _, f => f []
  | _+1, [], _ => 0
  | r+1, i::l, f => pick (r+1) l f + pick r l (fun I => f (i::I))

theorem ways_pos {n r : Nat} (h : r ≤ n) : 0 < ways r n := by
  induction n generalizing r with
  | zero => rw [show r=0 by omega,ways]; decide
  | succ n ih =>
    cases r with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      have := ih (r:=k) (by omega)
      rw [ways]; omega

theorem pick_le (r : Nat) (hd : J.Nodup) {f g : List (Fin d) → Nat}
    (h : ∀ I, I ⊆ J → I.Nodup → I.length=r → f I ≤ g I) :
    pick r J f ≤ pick r J g := by
  induction J generalizing r f g with
  | nil =>
    cases r with
    | zero => exact h [] (fun _ hh => hh) hd rfl
    | succ _ => simp [pick]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    cases r with
    | zero => exact h [] (by simp) .nil rfl
    | succ r =>
      rw [pick,pick]
      refine Nat.add_le_add (ih _ hl ?_) (ih _ hl ?_)
      · exact fun I hs hn => h I (fun _ hx => List.mem_cons_of_mem _ (hs hx)) hn
      · intro I hs hn ht
        apply h
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs hj)
        · exact List.nodup_cons.mpr ⟨fun x => hi (hs x),hn⟩
        · rw [List.length_cons,ht]

theorem pick_eq (r : Nat) (hd : J.Nodup) {f g : List (Fin d) → Nat}
    (h : ∀ I, I ⊆ J → I.Nodup → I.length=r → f I = g I) :
    pick r J f = pick r J g :=
  Nat.le_antisymm (pick_le r hd (fun i hs hn ht => Nat.le_of_eq (h i hs hn ht)))
    (pick_le r hd (fun i hs hn ht => Nat.le_of_eq (h i hs hn ht).symm))

variable (r : Nat) (J : List (Fin d))
theorem pick_plus (f g : List (Fin d) → Nat) :
    pick r J (fun I => f I + g I) = pick r J f + pick r J g := by
  induction J generalizing r f g with
  | nil => cases r <;> simp [pick]
  | cons i l ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [pick,pick,pick,ih,ih r (fun I => f (i::I)) (fun I => g (i::I))]
      omega

theorem pick_mul (k : Nat) (f : List (Fin d) → Nat) :
    pick r J (fun I => k*f I) = k*pick r J f := by
  induction J generalizing r f with
  | nil => cases r <;> simp [pick]
  | cons i l ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [pick,pick,ih,ih r (fun I => f (i::I)),Nat.mul_add]

theorem pick_const (k : Nat) : pick r J (fun _ => k) = ways r J.length*k := by
  induction J generalizing r with
  | nil => cases r <;> simp [pick,ways]
  | cons i l ih =>
    cases r with
    | zero => simp [pick,ways]
    | succ r =>
      rw [pick,List.length_cons,ways,ih,ih,Nat.add_mul]

theorem pick_census (f : List (Fin d) → Weight d) :
    pick r J (fun I => census 1 1 (f I)) =
      census 1 1 (fun v => pick r J (fun I => f I v)) := by
  induction J generalizing r f with
  | nil => cases r <;> simp [pick,census_const]
  | cons i l ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [pick,ih,ih r (fun I => f (i::I)),←census_add]
      rfl

end Ternary.Heron
