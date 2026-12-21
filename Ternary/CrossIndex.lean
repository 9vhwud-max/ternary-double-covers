import Ternary.CrossSaving

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

def Residual (L : List (Box d)) (p : Pair d) :=
  ∃ x, Seen L p x ∧ due L x ≠ 0

def Lists (L : List (Box d)) (C : List (Pair d)) :=
  ∀ p, Residual L p → p ∈ C

def Exact (L : List (Box d)) (C : List (Pair d)) :=
  C.Nodup ∧ (∀ p, p ∈ C ↔ Residual L p) ∧ ∀ b c, (b,c) ∈ C → (c,b) ∉ C

theorem extract (L : List (Box d)) : ∃ C, Exact L C := by
  obtain ⟨D,_,m,q⟩ := list_exists L
  obtain ⟨C,n,_,v⟩ := once (Residual L) D
  refine ⟨C,n,fun p => ⟨fun h => ((v p).mp h).2,fun h => ?_⟩,?_⟩
  · refine (v p).mpr ⟨(m p).mpr ?_,h⟩
    obtain ⟨x,u,_⟩ := h; exact ⟨x,u⟩
  · intro b c f h; exact q b c ((v _).mp f).1 ((v _).mp h).1

theorem worth (cov : Double L) (e : Residual L p) :
    9 ≤ pairs p.1 + pairs p.2 ∧
    ∃ x, Seen L p x ∧ due L x ≠ 0 ∧
      (∀ i, share L x p i ≠ 0 → axis p.1 i ≠ axis p.2 i ∧ Common L i x p.1 p.2) ∧
      (count L x = 2 ∨ 10 ≤ deg L x) := by
  obtain ⟨x,a,r⟩ := e
  refine ⟨long cov r a.1,x,a,r,fun _ => co_support cov a.1,?_⟩
  have := nz r
  have z : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have f := hot r
  unfold Hot at f; omega

theorem via_pairs (cov : Double L) (r : due L x ≠ 0)
    (m : ∀ p, Seen L p x → p ∈ C) :
    due L x ≤ 8 * total C (billAt L x) := by
  obtain ⟨D,g⟩ := list_exists L
  have v := hub cov (listed g) (nz r)
  have e : total D (billAt L x) ≤ total C (billAt L x) := by
    apply checkout g.1 _ _ id (by simp)
    intro p _ a
    refine ⟨m p ?_,Nat.le_refl _⟩
    unfold billAt at a
    split at a
    · rename_i t; exact ⟨t.1,t.2,by omega⟩
    contradiction
  unfold due; omega

theorem summed (L : List (Box d)) (C : List (Pair d)) :
    census 1 1 (fun x => total C (billAt L x)) = total C (Free.volume L) := by
  induction C with
  | nil => simp [census_const]
  | cons p T ih =>
    simp only [total_cons,census_add,ih]
    rw [show (fun x => billAt L x p) = row L p from funext (fun x => actual L x p)]
    rfl

theorem budget (cov : Double L) (idx : Lists L C) :
    Cross.bill L ≤ 8 * total C (Free.volume L) := by
  have point (y : Window d) : due L y ≤ 8 * total C (billAt L y) := by
    by_cases z : due L y = 0
    · rw [z]; omega
    exact via_pairs cov z (fun p t => idx p ⟨y,t,z⟩)
  have h := census_mono 1 1 point
  rw [census_mul,summed] at h
  exact h

theorem cap (L : List (Box d)) (C : List (Pair d)) :
    32 * total C (Free.volume L) ≤ 2^d * (C.length + total C (slot L)) := by
  have r (p : Pair d) : 32 * Free.volume L p ≤ 2^d * (1 + slot L p) := by
    have h := Free.capacity L p
    unfold slot; split
    · rw [Nat.mul_add,Nat.mul_one]; omega
    rename_i q; simpa using h.2 q
  have t := total_le C _ _ (fun p _ => r p)
  rw [total_scale,total_scale,total_plus,total_const,Nat.one_mul] at t
  exact t

theorem necessity (cov : Double L) (idx : Lists L C) (bad : L.length < 2^d) :
    96 * (2^d - L.length) + 289 ≤ C.length + total C (slot L) ∧
    48 * (2^d - L.length) + 145 ≤ C.length ∧
    (total C (slot L) = 0 → 385 ≤ C.length) := by
  have r := strict cov bad
  have u := Cross.budget cov idx
  have g := cap L C
  have a : 2^d * (96 * (2^d - L.length) + 288) < 2^d * (C.length + total C (slot L)) := by
    rw [show 96 * (2^d - L.length) + 288 = 4 * (24 * (2^d - L.length) + 72) by omega,
        Nat.mul_left_comm (2^d) 4]
    omega
  have := Nat.lt_of_mul_lt_mul_left a
  have t : total C (slot L) ≤ total C (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at t; omega

theorem required (cov : Double L) (bad : L.length < 2^d) :
    ∃ C, Exact L C ∧ 193 ≤ C.length ∧ (∀ p ∈ C, 9 ≤ pairs p.1 + pairs p.2) ∧
      (total C (slot L) = 0 → 385 ≤ C.length) := by
  obtain ⟨C,h⟩ := extract L
  have r := Cross.necessity cov (show Lists L C from fun p => (h.2.1 p).mpr) bad
  exact ⟨C,h,by omega,fun p m => (worth cov ((h.2.1 p).mp m)).1,r.2.2⟩

theorem sparse (cov : Double L) (idx : Lists L C) (s : C.length ≤ 192)
    {D : List (Pair d)} (h : Index L D) :
    2 * total D (Free.volume L) ≤ credit L D ∧ 2^d ≤ L.length := by
  have r : 2^d ≤ L.length := by
    apply Nat.le_of_not_lt; intro bad
    have := Cross.necessity cov idx bad; omega
  have a := Nat.mul_le_mul_left (2^d) r
  rw [←Nat.mul_pow,show 2*2=4 by decide] at a
  have := conservation cov h
  exact ⟨by omega,r⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cross
