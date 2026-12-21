import Ternary.SpanTightShadow
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

def area (g : Fin d → Nat) (s : Fin d → Cut) (x : Window d) : Prop :=
  ∀ k, if g k = 0 then axis x k = s k else axis x k ≠ none

noncomputable def grid (g : Fin d → Nat) (s : Fin d → Cut) (x : Window d) :=
  if area g s x then 1 else 0

theorem volume (g : Fin d → Nat) (s : Fin d → Cut) (c : ∀ k, g k ≤ 1) :
    census 1 1 (grid g s) = 3^sumI g := by
  induction d with
  | zero =>
    have t : area g s () := fun k => Fin.elim0 k
    simp [census,grid,t,sumI]
  | succ n ih =>
    let a (k : Fin n) := g k.succ
    let b (k : Fin n) := s k.succ
    let good (u : Cut) := if g 0=0 then u=s 0 else u≠none
    have row (u : Cut) (x : Window n) :
        grid g s (u,x) = if good u then grid a b x else 0 := by
      have t : area g s (u,x) ↔ good u ∧ area a b x := by
        constructor
        · intro p;exact ⟨p 0,fun k => p k.succ⟩
        intro p k
        cases k using Fin.cases with
        | zero => exact p.1
        | succ l => exact p.2 l
      by_cases v : good u <;> simp [grid,t,v]
    have q (x : Window n) : grid g s (none,x) + (grid g s (some 0,x) +
        grid g s (some 1,x)+grid g s (some 2,x)) = 3^(g 0) * grid a b x := by
      simp only [row,good]
      by_cases e : g 0=0
      · cases p : s 0 with
        | none => simp [e]
        | some v =>
          rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [e]
      have : g 0=1 := by have := c 0;omega
      simp [this];omega
    rw [census,sumI,Nat.pow_add]
    simp only [Nat.one_mul,q,census_mul,ih a b (fun k => c _)]
    rfl

theorem pin (f : Window d → Nat) (j : Fin d) :
    census 1 1 (fun x => if axis x j = none then allAt j f x else 0) = census 1 1 f := by
  have h := average j (fun x => if axis x j = none then allAt j f x else 0)
  have t (x) : allAt j (fun x => if axis x j = none then allAt j f x else 0) x = allAt j f x := by
    simp [allAt,sum4,sum3,axis_put_self,put_twice]
  rw [funext t,average] at h;omega

theorem any_nonzero (f : Window d → Nat) (k) (x) (v : allAt k f x ≠ 0) :
    ∃ u, f (put x k u) ≠ 0 := by
  apply Classical.byContradiction;intro no
  have z (u) : f (put x k u)=0 := Classical.byContradiction fun t => no ⟨u,t⟩
  simp [allAt,sum4,sum3,z] at v

theorem shadow_limit (g : Fin d → Nat) (cnt : sumI g = 4) (bit : ∀ k, g k ≤ 1)
    (f : Window d → Nat) (bin : ∀ x, f x ≤ 1)
    (small : ∀ k, g k=1 → census 1 1 (pr f k) ≤ 16 ∧
      4*census 1 1 f ≤ 3*census 1 1 (pr f k)) :
    census 1 1 f < 8 := by
  obtain ⟨k,ck⟩ : ∃ k, g k=1 := by
    apply Classical.byContradiction;intro no
    have z (k) : g k=0 := by have := bit k;have : g k ≠ 1 := fun e => no ⟨k,e⟩;omega
    rw [funext z,sumI_zero] at cnt;contradiction
  let n := census 1 1 f
  have l : n ≤ 12 := by have := small k ck;unfold n;omega
  have row (j) : census 1 1 (pr f j) + 4*n * g j ≤ 4*n + 16 * g j := by
    by_cases b : g j=1
    · have := small j b;rw [b];omega
    have q (x) : pr f j x ≤ allAt j f x := by unfold pr;split <;> omega
    have := census_mono 1 1 q
    rw [average] at this
    rw [show g j=0 by have := bit j;omega]
    unfold n;omega
  have r := sumI_mono row
  rw [sumI_add,sumI_mul,cnt,sumI_add,sumI_mul 16,cnt] at r
  have con : sumI (fun _ : Fin d => 4*n) = 4*(d*n) := by
    suffices ∀ m, sumI (fun _ : Fin m => 4*n) = 4*(m*n) from this d
    intro m;induction m with
    | zero => simp [sumI]
    | succ m ih => rw [sumI,ih,Nat.succ_mul m];omega
  rw [con] at r
  have b := shadows f bin l
  change 4*(d*n) ≤ _ + 2*B n at b
  change n < 8
  unfold B at b;omega

end Ternary.Active.Refine.Foot.Offset.SpanT
