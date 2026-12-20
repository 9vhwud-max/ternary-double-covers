import Ternary.Basin

/-! A counterexample with one five-axis block must have many failures
of the guard on both sides of the incidence relation. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x y : Window d} {i : Fin d}
open scoped Classical

def Candidate (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  ¬A i ∧ axis x i = none ∧ serves L i x

def Blocked (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  count L x = 0 ∧ Y L A x = 1 ∧
    ¬ ∃ i, Candidate L A x i ∧ ∀ u, Y L A (put x i u) = 1

def Conflict (L : List (Box d)) (A : Fin d → Prop) (x y : Window d) :=
  Blocked L A x ∧ active L A y = 1 ∧
    ∃ i, Candidate L A x i ∧ ∃ u, put x i u = y

def Spill (L : List (Box d)) (A : Fin d → Prop) (y : Window d) :=
  ∃ x, Conflict L A x y

noncomputable def number (P : Window d → Prop) :=
  census 1 1 (fun x => if P x then 1 else 0)

private theorem positive (cov : Double L) (z : count L x = 0)
    (a : Candidate L A x i) (u : Cut) (ne : put x i u ≠ x) : count L (put x i u) ≠ 0 := by
  have q := odd_unique cov i x a.2.2.1.1
  have t : put x i none = x := by rw [←a.2.1,put_back]
  have c : emptyAt L x = 1 := by simp [emptyAt,z]
  simp only [allAt,sum4,sum3,t,c] at q
  cases u with
  | none => exact False.elim (ne t)
  | some v =>
    have e : emptyAt L (put x i (some v)) = 0 := by
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    intro z'
    simp [emptyAt,z'] at e

theorem exit_arrow (cov : Double L) (conf : Conflict L A x y) :
    count L y ≠ 0 ∧ ∃ i j, ¬A i ∧ A j ∧ changes L i j := by
  obtain ⟨⟨z,a,_⟩,g,i,c,u,rfl⟩ := conf
  have ne : put x i u ≠ x := by
    intro e; rw [e] at g
    have := outside_odd (L:=L) (A:=A) x; omega
  refine ⟨positive cov z c u ne,?_⟩
  unfold active at g
  split at g
  · rename_i e
    obtain ⟨j,b,f⟩ := e
    have k : field L j x % 2 ≠ 1 := fun r => Y_eq.mp a ⟨j,b,r⟩
    exact ⟨i,j,c.1,b,x,u,c.2.2.1.1,by omega⟩
  contradiction

private theorem candidate (cov : Double L)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (b : Blocked L A x) : ∃ i, Candidate L A x i := by
  obtain ⟨z,a,_⟩ := b
  obtain ⟨i,s,e⟩ := starred cov z
  have off := Y_eq.mp a
  have g : ¬A i := fun t => off ⟨i,t,e⟩
  refine ⟨i,g,s,⟨e,?_⟩,axis x i,by rw [put_back,z]⟩
  intro j o
  exact Nat.le_of_eq (tied i j g (fun t => off ⟨j,t,o⟩))

private theorem weight (n : Nat) : w n ≤ 325 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n+5 => exact Nat.zero_le _

/-- It suffices to pay for all escaping children of *one* candidate
direction at each blocked hole not itself paid for. -/
theorem repair_bound (cov : Double L) (five : size A = 5)
    (dag : ∀ i, A i → sumI (band L A i) ≤ 3)
    (sm : L.length ≤ 2^d) (D P : Window d → Prop)
    (repair : ∀ x, Blocked L A x → ¬D x →
      ∃ i, Candidate L A x i ∧ ∀ u, active L A (put x i u) = 1 → P (put x i u)) :
    825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤
      128 * (5850 * number D + 4550 * number P) := by
  let B (x) := if count L x = 0 then (if D x then 1 else 0) else (if P x then 1 else 0)
  have setup : Setup L A B := by
    refine ⟨five,local_of_width (s:=2) dag,?_⟩
    intro x z k
    have no : ¬D x := by intro q; simp [Keep,B,z,q,occupied] at k
    have a : Y L A x = 1 := by simpa [Keep,B,z,no] using k
    obtain ⟨i,c,h⟩ : ∃ i, Candidate L A x i ∧
        ∀ u, active L A (put x i u) = 1 → P (put x i u) := by
      by_cases b : Blocked L A x
      · exact repair x b no
      have e : ∃ i, Candidate L A x i ∧ ∀ u, Y L A (put x i u) = 1 :=
        Classical.byContradiction fun n => b ⟨z,a,n⟩
      obtain ⟨i,c,r⟩ := e
      refine ⟨i,c,fun u g => False.elim ?_⟩
      have := r u; have := outside_odd (L:=L) (A:=A) (put x i u); omega
    refine ⟨i,c.1,c.2.1,c.2.2,fun u => ?_⟩
    by_cases e : put x i u = x
    · rw [e]; exact k
    have pos := positive cov z c u e
    by_cases t : P (put x i u)
    · simp [Keep,B,pos,t,occupied]
    have y : Y L A (put x i u) = 1 := by
      have : active L A (put x i u) ≠ 1 := fun g => t (h u g)
      have := outside_odd (L:=L) (A:=A) (put x i u); omega
    simp [Keep,B,pos,t,y]
  have bound (x : Window d) : penalty L A B w x ≤
      5850 * (if D x then 1 else 0) + 4550 * (if P x then 1 else 0) := by
    have := weight (h A x)
    have := outside_odd (L:=L) (A:=A) x
    rcases (show active L A x = 0 ∧ Y L A x = 1 ∨ active L A x = 1 ∧ Y L A x = 0 by omega)
        with ⟨g,a⟩|⟨g,a⟩ <;> by_cases z : count L x = 0 <;>
      by_cases r : D x <;> by_cases s : P x <;>
        simp [penalty,B,z,r,s,emptyAt,occupied,g,a] <;> omega
  have e := census_mono 1 1 bound
  rw [census_add,census_mul,census_mul] at e
  exact Nat.le_trans (costly cov setup sm) (Nat.mul_le_mul_left _ e)

theorem two_sides (cov : Double L) (five : size A = 5)
    (dag : ∀ i, A i → sumI (band L A i) ≤ 3)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sm : L.length ≤ 2^d) :
    825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤ 748800 * number (Blocked L A) ∧
    825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤ 582400 * number (Spill L A) := by
  have z : number (d:=d) (fun _ => False) = 0 := by
    simp [number,census_const]
  have a := repair_bound cov five dag sm (Blocked L A) (fun _ => False)
    (fun _ b no => False.elim (no b))
  have b := repair_bound cov five dag sm (fun _ => False) (Spill L A)
    (fun x g _ => by
      obtain ⟨i,c⟩ := candidate cov tied g
      exact ⟨i,c,fun u e => ⟨x,g,e,i,c,u,rfl⟩⟩)
  rw [z] at a b; omega

/-- Successive choices must avoid all previous left and right endpoints. -/
inductive Matching : (Window d → Window d → Prop) → Nat → Prop where
  | nil (R) : Matching R 0
  | cons {x y n R} : R x y → Matching (fun v w => R v w ∧ v ≠ x ∧ w ≠ y) n → Matching R (n+1)

private theorem one_word (x : Window d) : number (fun y => y = x) = 1 := by
  induction d with
  | zero => cases x; simp [number,census]; rfl
  | succ d ih =>
    obtain ⟨u,x⟩ := x
    have a := ih x
    unfold number at *
    have e : (fun v : Window (d+1) => if v = (u,x) then 1 else 0) =
        (fun v : Window (d+1) => if v.1 = u ∧ v.2 = x then 1 else 0) := by
      funext v
      split
      · rename_i g; subst v; simp
      rename_i g; rw [ite_eq_right (fun a => g (Prod.ext a.1 a.2))]
    rw [e,census]
    refine Eq.trans ?_ a
    apply congrArg (census 1 1)
    funext y
    cases u with
    | none => simp
    | some i =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp

private theorem maximal (R : Window d → Window d → Prop) :
    ∃ n D P, Matching R n ∧ number D ≤ n ∧ number P ≤ n ∧ ∀ x y, R x y → D x ∨ P y := by
  suffices ∀ k S, number (d:=d) (fun x => ∃ y, S x y) ≤ k →
      ∃ n D P, Matching S n ∧ number D ≤ n ∧ number P ≤ n ∧ ∀ x y, S x y → D x ∨ P y
    from this _ R (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S b
    by_cases e : ∃ x y, S x y
    · obtain ⟨x,y,e⟩ := e
      let T (v w) := S v w ∧ v ≠ x ∧ w ≠ y
      have u : number (fun v => ∃ w, T v w) + 1 ≤ number (fun v => ∃ w, S v w) := by
        rw [←one_word x]
        unfold number; rw [←census_add]
        apply census_mono; intro v
        by_cases l : v=x
        · subst v; simp [T,show ∃ w, S x w from ⟨y,e⟩]
        by_cases a : ∃ w, T v w
        · have z : ∃ w, S v w := by obtain ⟨w,t,_⟩ := a; exact ⟨w,t⟩
          simp [l,a,z]
        simp [l,a]
      obtain ⟨n,D,P,m,c,g,r⟩ := ih (number (fun v => ∃ w, T v w)) (by omega) T (Nat.le_refl _)
      have add (F : Window d → Prop) (a : Window d) :
          number (fun v => F v ∨ v = a) ≤ number F + 1 := by
        rw [←one_word a]
        unfold number; rw [←census_add]
        apply census_mono; intro v
        by_cases t : F v <;> simp [t]
      refine ⟨n+1,fun v => D v ∨ v=x,fun w => P w ∨ w=y,.cons e m,
        Nat.le_trans (add D x) (Nat.add_le_add_right c _),
        Nat.le_trans (add P y) (Nat.add_le_add_right g _),?_⟩
      intro v w s
      by_cases a : v=x
      · exact .inl (.inr a)
      by_cases q : w=y
      · exact .inr (.inr q)
      exact (r v w ⟨s,a,q⟩).imp Or.inl Or.inl
    exact ⟨0,fun _ => False,fun _ => False,.nil S,by simp [number,census_const],
      by simp [number,census_const],fun x y s => False.elim (e ⟨x,y,s⟩)⟩

theorem many_exits (cov : Double L) (five : size A = 5)
    (dag : ∀ i, A i → sumI (band L A i) ≤ 3)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sm : L.length ≤ 2^d) :
    ∃ n, Matching (Conflict L A) n ∧
      825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤ 1331200 * n := by
  obtain ⟨n,D,P,m,c,g,r⟩ := maximal (Conflict L A)
  refine ⟨n,m,?_⟩
  have := repair_bound cov five dag sm D P (fun x b no => by
    obtain ⟨i,a⟩ := candidate cov tied b
    exact ⟨i,a,fun u e => (r x _ ⟨b,e,i,a,u,rfl⟩).resolve_left no⟩)
  omega

end Ternary.Active.Refine.Cascade
