import Ternary.FootFinite

/-!
# Intersections and side disagreements

A distinct side leaves at most one common odd letter on the four-cut
grid. After summing over ordered pairs, remove exactly one diagonal
copy per box occurrence.
-/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d : Nat} {B : List (Box 5)} {J : Window 5 → Nat}

def apart (b c : Box 5) := sumI (fun i => if axis b i = axis c i then 0 else 1)

private def dist (b c : Box d) := sumI (fun i => if axis b i = axis c i then 0 else 1)

private def common (s t : Side) :=
  sum4 (fun u => (overlap u s%2) * (overlap u t%2))

private theorem width (s t : Side) :
    common s t ≤ if s=t then 2 else 1 := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert a b; decide

private theorem factor_hit (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  have z : overlap u b.1%2=0 ∨ overlap u b.1%2=1 := by omega
  rcases z with e|e <;> simp [e]

private theorem factor_both (b c : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
      ((overlap u b.1%2)*(overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
  rw [factor_hit,factor_hit c]
  ac_rfl

private theorem volume (b c : Box d) :
    dist b c ≤ d ∧ census 1 1 (fun x => oddHit x b * oddHit x c) ≤ 2^(d-dist b c) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨lo,up⟩ := ih b.2 c.2
    have e : dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 := rfl
    have prod : census 1 1 (fun x => oddHit x b * oddHit x c) =
        common b.1 c.1 * census 1 1 (fun x => oddHit x b.2 * oddHit x c.2) := by
      rw [census,←census_mul]
      apply congrArg (census 1 1)
      funext x
      simp only [factor_both,common,sum4,sum3,Nat.one_mul,Nat.add_mul]
    have f := Nat.mul_le_mul (width b.1 c.1) up
    rw [e,prod]
    by_cases same : b.1=c.1
    · rw [ite_eq_left same,Nat.zero_add]
      rw [ite_eq_left same] at f
      refine ⟨by omega,?_⟩
      rw [show d+1-dist b.2 c.2=d-dist b.2 c.2+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
      exact f
    rw [ite_eq_right same]
    rw [ite_eq_right same,Nat.one_mul] at f
    rw [show d+1-(1+dist b.2 c.2)=d-dist b.2 c.2 by omega]
    exact ⟨by omega,f⟩

theorem pair_volume (J : Window 5 → Nat) (bin : ∀ x, J x ≤ 1) (b c : Box 5) :
    apart b c ≤ 5 ∧
      census 1 1 (fun x => J x * (oddHit x b * oddHit x c)) ≤ 2^(5-apart b c) := by
  obtain ⟨lo,up⟩ := volume b c
  refine ⟨lo,Nat.le_trans ?_ up⟩
  apply census_mono
  intro x
  simpa using Nat.mul_le_mul_right (oddHit x b * oddHit x c) (bin x)

theorem pair_cap (J : Window 5 → Nat) (bin : ∀ x, J x ≤ 1) (b c : Box 5) :
    let n := census 1 1 (fun x => J x * (oddHit x b * oddHit x c))
    n * apart b c ≤ n + 8 := by
  obtain ⟨k,s⟩ := pair_volume J bin b c
  dsimp only
  rcases (show apart b c=0 ∨ apart b c=1 ∨ apart b c=2 ∨ apart b c=3 ∨
      apart b c=4 ∨ apart b c=5 by omega) with e|e|e|e|e|e <;>
    rw [e] at s ⊢ <;> (simp only [Nat.reduceSub,Nat.reducePow] at s; omega)


private theorem remove_one {α : Type} (A : List α) (u v : α → Nat)
    (bound : ∀ c, u c ≤ v c + 8) (b : α) (hb : b ∈ A) (zero : u b=0) :
    total A u + v b + 8 ≤ total A v + 8*A.length := by
  induction A with
  | nil => simp at hb
  | cons a A ih =>
    simp only [total_cons,List.length_cons]
    rcases List.mem_cons.mp hb with eq|inA
    · subst a
      have e := total_le A u (fun c => v c + 8) (fun c _ => bound c)
      rw [total_plus,total_const] at e
      omega
    have := ih inA
    have := bound a
    omega

private def nPair (J : Window 5 → Nat) (b c : Box 5) :=
  census 1 1 (fun x => J x * (oddHit x b * oddHit x c))

private theorem diagonal (J : Window 5 → Nat) (b : Box 5) :
    nPair J b b = area J b := by
  unfold nPair area
  apply congrArg (census 1 1)
  funext x
  unfold hits oddHit
  rcases (by omega : vol x b%2=0 ∨ vol x b%2=1) with e|e <;> simp [e]

private theorem row_total (t : Trial B J) (b : Box 5) (hb : b∈B) :
    total B (nPair J b) = 2*area J b := by
  unfold nPair
  rw [←census_total 1 1 B (fun x c => J x*(oddHit x b * oddHit x c))]
  unfold area
  rw [←census_mul]
  apply congrArg (census 1 1)
  funext x
  rw [total_scale,total_scale]
  change J x * (oddHit x b * count B x) = 2*(J x*oddHit x b)
  by_cases z : J x=0
  · simp [z]
  rcases t.mass x (by have := t.binary x; omega) with e|e
  · have a : oddHit x b ≤ count B x := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem hb
      rw [eq]
      simp only [count,total,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      omega
    have y : oddHit x b = 0 := by omega
    simp [y]
  rw [e]
  ac_rfl

theorem row_cap (t : Trial B J) (b : Box 5) (hb : b ∈ B) :
    total B (fun c => census 1 1 (fun x => J x * (oddHit x b * oddHit x c)) *
      apart b c) ≤ area J b + 8*(B.length-1) := by
  have zero : nPair J b b * apart b b = 0 := by simp [apart,sumI_zero]
  have r := remove_one B (fun c => nPair J b c * apart b c) (nPair J b)
    (fun c => pair_cap J t.binary b c) b hb zero
  rw [diagonal,row_total t b hb] at r
  unfold nPair at r
  omega

theorem sum_cap {B : List (Box 5)} {J : Window 5 → Nat} (t : Trial B J) :
    total B (fun b => total B (fun c => census 1 1
      (fun x => J x * (oddHit x b * oddHit x c)) * apart b c)) ≤
      2*subtotal J (occupied B) + 8*B.length*(B.length-1) := by
  have s := total_le B _ _ (fun b hb => row_cap t b hb)
  rw [total_plus,total_const,sum_area,t.totals.1,Nat.mul_right_comm 8] at s
  exact s

end Ternary.Active.Refine.Foot
