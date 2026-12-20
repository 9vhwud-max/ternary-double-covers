import Ternary.FootPack

/-! Compress the occupied box occurrences and the core to the actual
coordinate fibre, without assuming an exact double cover of that fibre. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d s : Nat} {L : List (Box d)} {K : Window d → Nat}

def Fixed (f : Fin d → Nat) (a : Window d) (g : Window d → Nat) :=
  ∀ c, g c ≠ 0 → ∀ j, f j = 0 → axis c j = axis a j

structure Section (f : Fin d → Nat) (a : Window d) (s : Nat) where
  lift : Window s → Window d
  side : Box d → Box s
  move : ∀ i, f i ≠ 0 → ∃ j, ∀ x u, lift (put x j u) = put (lift x) i u
  integral : ∀ g, Fixed f a g → census 1 1 (fun x => g (lift x)) = census 1 1 g
  trace : ∀ b y, oddHit (lift y) b ≠ 0 → ∀ x, oddHit (lift x) b = oddHit x (side b)

private theorem drop_head (b : Box (d+1)) (y : Window (d+1)) (h : oddHit y b ≠ 0) :
    oddHit y.2 b.2 ≠ 0 ∧ ∀ x : Window d, oddHit (d:=d+1) (y.1,x) b = oddHit x b.2 := by
  change overlap y.1 b.1 * vol y.2 b.2 % 2 ≠ 0 at h
  rw [Nat.mul_mod] at h
  have t : overlap y.1 b.1 % 2 = 1 := by
    by_cases e : overlap y.1 b.1 % 2 = 0
    · simp [e] at h
    omega
  simp only [t,Nat.one_mul,Nat.mod_mod] at h
  refine ⟨h,fun x => ?_⟩
  change overlap y.1 b.1 * vol x b.2 % 2 = vol x b.2 % 2
  rw [Nat.mul_mod,t,Nat.one_mul,Nat.mod_mod]

private theorem tail_fix {a : Window (d+1)} {g : Window (d+1) → Nat}
    {f : Fin (d+1) → Nat} (e : Fixed f a g) (u : Cut) :
    Fixed (fun j => f j.succ) a.2 (fun x => g (u,x)) :=
  fun x nz j => e (u,x) nz j.succ

private theorem sum_head (g : Window (d+1) → Nat) :
    census 1 1 g = sum4 (fun u => census 1 1 (fun x => g (u,x))) := by
  simp only [census,sum4,sum3,Nat.one_mul,census_add]

theorem compress (f : Fin d → Nat) (a : Window d) (u : ∀ i, f i ≤ 1) :
    Nonempty (Section f a (sumI f)) := by
  induction d with
  | zero =>
    exact ⟨fun x => x, fun b => b,fun i => Fin.elim0 i, fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨q⟩ := ih (fun j => f j.succ) a.2 (fun j => u j.succ)
    rw [sumI]
    by_cases z : f 0 = 0
    · rw [z,Nat.zero_add]
      refine ⟨fun x => (a.1,q.lift x),fun b => q.side b.2,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => intro; contradiction
        | succ i =>
          intro nz
          obtain ⟨j,p⟩ := q.move i nz
          exact ⟨j,fun x v => congrArg (fun y => (a.1,y)) (p x v)⟩
      · intro g e
        refine Eq.trans (q.integral _ (tail_fix e a.1)) ?_
        conv => rhs; rw [census]
        apply congrArg (census 1 1)
        funext c
        have zero (v) (ne : v ≠ a.1) : g (v,c) = 0 :=
          Classical.byContradiction fun m => ne (e (v,c) m 0 z)
        have h0 := zero none; have h1 := zero (some 0)
        have h2 := zero (some 1); have h3 := zero (some 2)
        cases t : a.1 with
        | none => simp [t] at h1 h2 h3; omega
        | some k =>
          rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
            simp [t] at h0 h1 h2 h3 <;> omega
      · intro b y m x
        have k := drop_head b (a.1,q.lift y) m
        exact (k.2 (q.lift x)).trans (q.trace _ _ k.1 x)
    · have : f 0 = 1 := by have := u 0; omega
      rw [this,Nat.add_comm 1]
      refine ⟨fun x => (x.1,q.lift x.2),fun b => (b.1,q.side b.2),?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact fun _ => ⟨0,fun _ _ => rfl⟩
        | succ i =>
          intro nz
          obtain ⟨j,p⟩ := q.move i nz
          exact ⟨j.succ,fun x v => congrArg (fun y => (x.1,y)) (p x.2 v)⟩
      · intro g e
        rw [sum_head,sum_head g]
        exact congrArg sum4 (funext fun v => q.integral _ (tail_fix e v))
      · intro b y m x
        have k := drop_head b (y.1,q.lift y.2) m
        have h := q.trace b.2 y.2 k.1 x.2
        change (overlap x.1 b.1 * vol (q.lift x.2) b.2) % 2 =
          (overlap x.1 b.1 * vol x.2 (q.side b.2)) % 2
        unfold oddHit at h
        rw [Nat.mul_mod,h,← Nat.mul_mod]

variable {f : Fin d → Nat} {a : Window d}

theorem witness (K : Window d → Nat) (b : Box d) (n : area K b ≠ 0) :
    ∃ x, K x ≠ 0 ∧ oddHit x b ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have z : hits K b = fun _ => 0 := by
    funext v
    by_cases e : K v = 0
    · simp [hits,e]
    have t : oddHit v b = 0 := Classical.byContradiction fun q => no ⟨v,e,q⟩
    simp [hits,t]
  simp [area,z,census_const] at n

theorem Section.restrict_hits (q : Section f a s) (fixed : Fixed f a K) (b : Box d)
    (n : area K b ≠ 0) :
    (∀ x, oddHit (q.lift x) b = oddHit x (q.side b)) ∧
    area (fun x => K (q.lift x)) (q.side b) = area K b := by
  have e := q.integral (hits K b) (fun c u => fixed c (fun z => by simp [hits,z] at u))
  have t : ∃ x, oddHit (q.lift x) b ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z (x) : oddHit (q.lift x) b = 0 := Classical.byContradiction fun nz => no ⟨x,nz⟩
    apply n
    unfold area; rw [←e]; simp only [hits,z,Nat.mul_zero,census_const,Nat.zero_mul]
  obtain ⟨x,u⟩ := t
  have m := q.trace b x u
  refine ⟨m,?_⟩
  unfold area; rw [←e]; simp only [hits,m]; rfl

def Section.project (q : Section f a s) (K : Window d → Nat) (L : List (Box d)) :=
  (L.filter (fun b => decide (area K b ≠ 0))).map q.side

theorem Section.length (q : Section f a s) (K : Window d → Nat) (L : List (Box d)) :
    (q.project K L).length = total L (used K) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    by_cases n : area K b = 0 <;>
      simp [project,used,n,Nat.add_comm] at ih ⊢ <;> omega

theorem Section.mass (q : Section f a s) (fixed : Fixed f a K) (L : List (Box d))
    (x : Window s) (m : K (q.lift x) = 1) :
    count (q.project K L) x = count L (q.lift x) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    by_cases n : area K b = 0
    · have z := point_lower (hits K b) (q.lift x)
      change _ ≤ area K b at z
      simp only [hits,m,Nat.one_mul,n] at z
      simp [count,project,n,Nat.eq_zero_of_le_zero z] at ih ⊢
      exact ih
    have e := (q.restrict_hits fixed b n).1 x
    simp [count,project,n,e] at ih ⊢
    exact ih

end Ternary.Active.Refine.Foot
