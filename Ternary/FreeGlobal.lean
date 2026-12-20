import Ternary.FreeBalance

/-! An obstruction with no dimension, graph or localization hypothesis.
Reversing an ordered pair cannot give a second entry. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}

def Qualifies (L : List (Box d)) (p : Pair d) :=
  ∃ x, Seen L p x

def Catalogue (L : List (Box d)) (C : List (Pair d)) :=
  C.Nodup ∧ (∀ p, p ∈ C ↔ Qualifies L p) ∧
    ∀ b c, (b,c) ∈ C → (c,b) ∉ C

theorem list_exists (L : List (Box d)) : ∃ C, Catalogue L C := by
  obtain ⟨C,n,_,g⟩ := once (Qualifies L) (L.flatMap fun b => L.map fun c => (b,c))
  have m (p) : p ∈ C ↔ Qualifies L p := by
    rw [g]
    refine ⟨And.right,fun r => ⟨?_,r⟩⟩
    obtain ⟨x,q,_⟩ := r
    obtain ⟨a,t⟩ := first_mem q
    exact List.mem_flatMap.mpr ⟨p.1,(Foot.Offset.Carrier.marked.mp a).1,
      List.mem_map.mpr ⟨p.2,(Foot.Offset.Carrier.marked.mp t).1,rfl⟩⟩
  refine ⟨C,n,m,?_⟩
  intro b c a f
  obtain ⟨x,h,_,u⟩ := (m _).mp a
  obtain ⟨y,q,_⟩ := (m _).mp f
  have e := fixed_order h q
  subst c
  have := (widths L x (b,b)).2
  simp [dist,sumI_zero] at this; omega

theorem listed (q : Catalogue L C) : Index L C :=
  fun p x s => (q.2.1 p).mpr ⟨x,s⟩

theorem properties (cov : Double L) (s : Qualifies L p) :
    ∃ x, First L p x ∧ 4 ≤ width L x p ∧
      (∀ i, share L x p i ≠ 0 → axis p.1 i ≠ axis p.2 i ∧ Common L i x p.1 p.2) ∧
      (count L x = 2 ∨ 10 ≤ deg L x) := by
  obtain ⟨x,m,h,k⟩ := s
  refine ⟨x,m,k,fun i => co_support cov m,?_⟩
  have u : count L x ≠ 0 := by
    obtain ⟨t,e,_⟩ := m
    rw [←point_size,e,List.length_cons]; omega
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold Hot at h; omega

noncomputable def slot (L : List (Box d)) (p : Pair d) :=
  if Flexible L p then 1 else 0

theorem count_bound (cov : Double L) (idx : Index L C) :
    96 * 2^d + 16 * total L rate ≤
      96 * L.length + C.length + total C (slot L) := by
  have r (p : Pair d) : 32 * Free.volume L p ≤ 2^d * (1 + slot L p) := by
    have h := Free.capacity L p
    unfold slot; split
    · rw [Nat.mul_add,Nat.mul_one]; omega
    rename_i q; simpa using h.2 q
  have t := total_le C _ _ (fun p _ => r p)
  rw [total_scale,total_scale,total_plus,total_const,Nat.one_mul] at t
  have v := saved_bound cov
  have a := conservation cov idx
  unfold credit at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^d) 96,
    Nat.mul_left_comm (2^d) 96,Nat.mul_left_comm (2^d) 16,
    ←Nat.mul_pow,show 2*2=4 by decide]
  rw [Nat.mul_add] at t
  omega

theorem necessity (cov : Double L) (idx : Index L C) (bad : L.length < 2^d) :
    96 * (2^d - L.length) + 288 ≤ C.length + total C (slot L) ∧
    48 * (2^d - L.length) + 144 ≤ C.length ∧
    (total C (slot L) = 0 → 384 ≤ C.length) := by
  have a := count_bound cov idx
  have u := minimum cov (dimension cov bad)
  have t : total C (slot L) ≤ total C (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at t
  omega

theorem required (cov : Double L) (bad : L.length < 2^d) :
    ∃ C, Catalogue L C ∧ 192 ≤ C.length ∧
      (total C (slot L) = 0 → 384 ≤ C.length) := by
  obtain ⟨C,h⟩ := list_exists L
  have r := necessity cov (listed h) bad
  exact ⟨C,h,by omega,r.2.2⟩

theorem sparse (cov : Double L) (idx : Index L C) (size : C.length ≤ 191) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro bad
  have := necessity cov idx bad; omega

end Ternary.Active.Refine.Foot.Offset.Free
