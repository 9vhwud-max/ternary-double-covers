import Ternary.OrbitHeavy

/-! Only the ordinary triangles require tickets when d = 9. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {L : List (Box 9)} {i j : Fin 9} {x : Window 9} {b : Box 9}
  {B : List (Box 9)} {A : Box 9 → Fin 9 → Window 9 → Nat}

structure Tri (L B : List (Box 9)) (A : Box 9 → Fin 9 → Window 9 → Nat)
    : Prop extends Legal L B A where
  full : ∀ i x, Request L i x → allAt i (count L) x = 6 → ∃ b ∈ B, A b i x = 1

noncomputable def rent (L : List (Box 9)) (x : Window 9) :=
  min (9*price L 8 x) (64*(deg L x-1))

private theorem light (cov : Double L) (p : Hot L x) :
    count L x = 2 ∧ 4 ≤ deg L x := by
  have h := nine L x
  have z : count L x ≠ 0 := by
    intro t
    have v (i) : bit L x i = 0 := by simp [bit,t]
    simp [Hot,deg,funext v,sumI_zero] at p
  have f : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  unfold Hot at p; omega

theorem prepaid (cov : Double L) (r : Tri L B A) (x : Window 9) :
    576*need L x ≤ 64*sumI (fun i => ask L i x) +
      9*total B (fun b => sumI (fun i => ticket L A 8 b i x)) := by
  by_cases n : Hot L x
  case neg =>
    unfold Hot at n; rw [need,Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨a,k⟩ := light cov n
  have f (i : Fin 9) : rent L x * bit L x i ≤
      64*ask L i x + 9*total B (fun b => ticket L A 8 b i x) := by
    by_cases p : bit L x i = 0
    · simp [p]
    have e : bit L x i = 1 := by unfold bit at *; split at p <;> simp_all
    rw [e,Nat.mul_one]
    by_cases m : allAt i (count L) x = 6
    · obtain ⟨b,h,u⟩ := r.full _ _ ⟨n,p⟩ m
      have v := item (fun b => ticket L A 8 b i x) h
      rw [ticket,u,Nat.one_mul] at v; unfold rent; omega
    rw [ask,ite_eq_left ⟨a,m⟩,e,Nat.mul_one]; unfold rent; omega
  have g := sumI_mono f
  rw [sumI_mul,sumI_add,sumI_mul,sumI_mul,sumI_swap B (fun i b => ticket L A 8 b i x)] at g
  apply Nat.le_trans _ g
  change 576*need L x ≤ rent L x * deg L x
  have t := nine L x
  have m : deg L x = 4 ∨ deg L x = 5 ∨ deg L x = 6 ∨ deg L x = 7 ∨
      deg L x = 8 ∨ deg L x = 9 := by omega
  unfold need rent price
  rw [a]
  rcases m with h|h|h|h|h|h <;> rw [h] <;> decide

theorem pure_cost (cov : Double L) (r : Tri L B A) {g : Box 9 → Nat}
    (ok : ∀ b ∈ B, Good A 8 b (g b)) :
    64*(6*512 + total L rate) ≤ 64*(6*L.length) + total B g := by
  have a := total_le B _ (fun b => 2^9*g b) (fun b m => budget cov r.toLegal (ok b m))
  rw [total_scale B g,total_scale] at a
  have u := census_mono 1 1 (prepaid cov r)
  rw [census_mul,census_add,census_mul,census_mul,
    census_total 1 1 B (fun x b => sumI (fun i => ticket L A 8 b i x))] at u
  have m := census_mono 1 1 (spare cov)
  rw [census_add,census_add,census_add,census_const,census_mul,census_mul,census_mul,
    census_add,census_add,census_mul,census_mul,census_mul,census_count] at m
  have f := sumI_mono (self_paid cov)
  rw [←census_sumI 1 1 (ask L),←census_sumI 1 1 (give L)] at f
  have t := saved_bound cov
  have k := cover cov
  unfold holes at k
  rw [show 1+3*1=4 by rfl] at m
  omega

theorem pure_needed (cov : Double L) (r : Tri L B A) {g : Box 9 → Nat}
    (ok : ∀ b ∈ B, Good A 8 b (g b)) (v : L.length < 512) :
    64*(6*(512-L.length) + 18) ≤ total B g := by
  have e := pure_cost cov r ok
  have f := minimum cov (Nat.le_refl _)
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
