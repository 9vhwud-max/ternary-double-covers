import Ternary.DualWitness

/-! The same pair may appear in many islands. Enter it just once,
with at most one bonus slot for parallel simultaneous completions. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier
variable {C : List (Pair d)}

def Records (L : List (Box d)) (K : Window d → Nat) (C : List (Pair d)) :=
  ∀ x p, Claim L K p x → p ∈ C

theorem captured (w : Five L) (bin : ∀ x, K x ≤ 1) (m : Records L K C) :
    subtotal K (load L) ≤ total C (amount L K) := by
  have row (y : Window d) : K y * load L y ≤ total C (fun p => used L K p y) := by
    by_cases z : K y = 0
    · simp [z]
    by_cases a : load L y = 0
    · simp [a]
    have e : K y = 1 := by have := bin y; omega
    obtain ⟨b,c,h⟩ := two (size_spec w a).1
    have u : Claim L K (b,c) y := ⟨e,a,h⟩
    obtain ⟨l,r,g⟩ := List.append_of_mem (m _ _ u)
    have q : used L K (b,c) y = load L y := ite_eq_left u
    rw [g,e]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons,q]
    omega
  have h := census_mono 1 1 row
  have e (M : List (Pair d)) : census 1 1 (fun y => total M (fun p => used L K p y)) =
      total M (amount L K) := by
    induction M with
    | nil => simp [census_const]
    | cons p T ih => simp only [total_cons,census_add,ih]; rfl
  rw [e] at h
  exact h

theorem aggregate (cov : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1)
    (cl : ClosedOn L K) (a : Funded L K) (m : Records L K C) :
    2160 * 4^d + 9*(2^d * total L (feeBox L)) + slack L + surplus L K ≤
      2160*(2^d*L.length) + 18 * total C (premiumCap L) := by
  have v := captured w bin m
  have e := total_le C (amount L K) (premiumCap L) (fun p _ => physical_cap cov w K p)
  have := cross cov w bin cl a
  omega

theorem joint_bound (cov : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1)
    (cl : ClosedOn L K) (a : Funded L K) (m : Records L K C) :
    480 * 2^d + 2 * total L (feeBox L) ≤
      480 * L.length + 5 * (C.length + total C (doubleSlot L K)) := by
  have b := total_le C _ _ (fun p _ => capacity cov w K p)
  have s (M : List (Pair d)) :
      total M (fun p => 1 + doubleSlot L K p) = M.length + total M (doubleSlot L K) := by
    induction M with
    | nil => rfl
    | cons p M ih => rw [total_cons,total_cons,List.length_cons,ih]; omega
  rw [total_scale,total_scale,s,Nat.mul_assoc 40] at b
  have v := captured w bin m
  have h := cross cov w bin cl a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 480,Nat.mul_left_comm (2^d) 480,
    Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 5,←Nat.mul_pow,show 2*2=4 by decide]
  omega

private theorem pick_once {α : Type} (p : α → Prop) (A : List α) :
    ∃ C : List α, C.Nodup ∧ ∀ x, x ∈ C ↔ x ∈ A ∧ p x := by
  induction A with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a t ih =>
    obtain ⟨C,n,q⟩ := ih
    by_cases h : p a ∧ a ∉ C
    · refine ⟨a::C,List.nodup_cons.mpr ⟨h.2,n⟩,?_⟩
      intro x
      by_cases e : x = a
      · simp [e,h.1]
      simp [e,q]
    refine ⟨C,n,?_⟩
    intro x
    by_cases e : x = a
    · subst x
      simp only [List.mem_cons,true_or,true_and]
      exact ⟨fun m => ((q a).mp m).2,fun g => Classical.byContradiction fun k => h ⟨g,k⟩⟩
    simp [e,q]


theorem distinct_pairs (cov : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1)
    (cl : ClosedOn L K) (a : Funded L K) (v : L.length < 2^d) :
    ∃ C : List (Pair d), C.Nodup ∧ (∀ e, e ∈ C ↔ ∃ x, Claim L K e x) ∧
      (∀ e ∈ C, Fan L e.1 e.2 3) ∧
      96 * (2^d - L.length) + 27 ≤ C.length + total C (doubleSlot L K) ∧
      48 * (2^d - L.length) + 14 ≤ C.length ∧ 62 ≤ C.length ∧
      (total C (doubleSlot L K) = 0 → 123 ≤ C.length) := by
  have atE (e : Pair d) (p : ∃ x, Claim L K e x) : Fan L e.1 e.2 3 := by
    obtain ⟨x,_,j,g⟩ := p; exact (rated cov w j g).1
  obtain ⟨C,n,p⟩ := pick_once (fun e => ∃ x, Claim L K e x) (L.flatMap fun b => L.map fun c => (b,c))
  have l (e) : e ∈ C ↔ ∃ x, Claim L K e x := by
    rw [p]
    refine ⟨And.right,fun m => ⟨?_,m⟩⟩
    obtain ⟨s,t,_⟩ := supported (atE e m)
    exact List.mem_flatMap.mpr ⟨e.1,s,List.mem_map.mpr ⟨e.2,t,rfl⟩⟩
  have m : Records L K C := fun x e h => (l e).mpr ⟨x,h⟩
  have r := joint_bound cov w bin cl a m
  have f := section_floor cov (dimension cov v)
  have u : total C (doubleSlot L K) ≤ total C (fun _ => 1) := by
    apply total_le; intro b _; unfold doubleSlot additional; repeat' first | omega | split
  rw [total_const] at u
  exact ⟨C,n,l,fun e g => atE e ((l e).mp g),by omega,by omega,by omega,by omega⟩

theorem sixty_two (cov : Double L) (w : Five L) (v : L.length < 2^d) :
    ∃ C : List (Pair d), C.Nodup ∧ (∀ e ∈ C, Fan L e.1 e.2 3) ∧ 62 ≤ C.length ∧
      (total C (doubleSlot L (fun _ => 1)) = 0 → 123 ≤ C.length) := by
  have f : Funded L (fun _ => 1) := by simp [Funded,subtotal,Cascade.outside]
  obtain ⟨C,n,_,q,_,_,r,s⟩ := distinct_pairs cov w (fun _ => Nat.le_refl 1)
    (by intro _ _ _ _; rfl) f v
  exact ⟨C,n,q,r,s⟩

end Ternary.Active.Refine.Foot.Offset.Dual
