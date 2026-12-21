import Ternary.FoldPayArm

/-! Divide a binary source cube into three-axis slices. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


private theorem ext_row (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))


private theorem point_mass (x : Window d) :
    census 1 1 (fun y => if y=x then 1 else 0) = 1 := by
  have eq (x y : Window d) : Shell (fun _ => 0) y x ↔ y=x := by
    constructor
    · intro h;apply ext_row;intro i
      have q := h i
      simp only [slot,show (0:Nat) ≠ 1 by decide,ite_false] at q;exact q.symm
    rintro rfl i; simp [slot]
  have t := card_shell (fun _ => 0) x
  unfold shell at t
  simp only [eq,sumI_zero,Nat.pow_zero] at t
  exact Nat.le_antisymm t (delta x)


theorem small_cap (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → Cluster L y x) (f : ∀ x, P x → Fan x y i j k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 2 := by
  have s (x z) (p : P x) (q : P z) : Same x z y := by
    intro t
    by_cases a : t=i ∨ t=j ∨ t=k
    · exact ⟨fun _ => ((f _ q t).1 a).2.2,fun _ => ((f _ p t).1 a).2.2⟩
    have := (f _ p t).2 a;have := (f _ q t).2 a;grind
  by_cases ex : ∃ x, P x
  case neg =>
    have n (x) : ¬ P x := fun p => ex ⟨x,p⟩
    simp [n,census_const]
  obtain ⟨x,p⟩ := ex
  obtain ⟨z,pz,t⟩ : ∃ z, P z ∧ ∀ u, P u → u=x ∨ u=z := by
    by_cases ez : ∃ z, P z ∧ x ≠ z
    · obtain ⟨z,q,xz⟩ := ez
      refine ⟨z,q,?_⟩;intro u r
      by_cases a : u=x
      · exact .inl a
      exact .inr (Classical.byContradiction fun k => no_trio h w (m x p) (m z q)
        (m u r) (s x z p q) (s x u p r) (f x p) ij ik jk xz (Ne.symm a) (Ne.symm k))
    exact ⟨x,p,fun u r => .inl (Classical.byContradiction fun k => ez ⟨u,r,Ne.symm k⟩)⟩

  have l (u) : (if P u then 1 else 0) ≤ (if u=x then 1 else 0) + (if u=z then 1 else 0) := by
    split
    · rename_i hu
      rcases t u hu with rfl|rfl <;> simp
    omega
  have := census_mono 1 1 l
  rw [census_add,point_mass,point_mass] at this;exact this

def dropAxis (M : Fin d → Nat) (i t : Fin d) := if t=i then 0 else M t

theorem dropped {M : Fin d → Nat} (mi : M i = 1) :
    sumI (dropAxis M i) + 1 = sumI M := by
  rw [←sumI_delta i,←sumI_add]
  apply congrArg sumI;funext t;unfold dropAxis
  by_cases e : t=i
  · simp [e,mi]
  simp [e]

theorem chooseOne {M : Fin d → Nat} (b : ∀ i, M i ≤ 1) (s : 0 < sumI M) :
    ∃ i, M i = 1 := by
  apply Classical.byContradiction;intro n
  have e : M = fun _ => 0 := funext fun i => by
    have u := b i; have m : M i ≠ 1 := fun eq => n ⟨i,eq⟩;omega
  rw [e,sumI_zero] at s;omega

private theorem chooseThree {M : Fin d → Nat} (b : ∀ i, M i ≤ 1) (s : sumI M = 3) :
    ∃ i j k : Fin d, i≠j ∧ i≠k ∧ j≠k ∧ ∀ t, M t = 1 ↔ t=i ∨ t=j ∨ t=k := by
  obtain ⟨i,mi⟩ := chooseOne b (by omega)
  have a := dropped mi
  have bb (t) : dropAxis M i t ≤ 1 := by unfold dropAxis;split <;> simp [b]
  obtain ⟨j,mj⟩ := chooseOne bb (by omega)
  have c := dropped mj
  have cc (t) : dropAxis (dropAxis M i) j t ≤ 1 := by unfold dropAxis;grind
  obtain ⟨k,mk⟩ := chooseOne cc (by omega)
  have l : ∀ t, (if t=k then 1 else 0) ≤ dropAxis (dropAxis M i) j t := by
    intro t;split <;> grind
  have eq := full_sum l (by rw [sumI_delta];omega)
  refine ⟨i,j,k,?_,?_,?_,?_⟩
  · intro e;subst j;simp [dropAxis] at mj
  · intro e;subst k;simp [dropAxis] at mk
  · intro e;subst k;simp [dropAxis] at mk
  intro t
  have := eq t
  unfold dropAxis at this mj mk;grind

private theorem two_letters (v : Cut) :
    ∃ a b : Cut, ∀ q : Cut, v ≠ none → q ≠ none → q ≠ v → q=a ∨ q=b := by
  cases v
  · exact ⟨none,none,by simp⟩
  rename_i k
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact ⟨some 1,some 2,by intro q; cases q <;> simp; intro u;omega⟩
  · exact ⟨some 0,some 2,by intro q; cases q <;> simp; intro u;omega⟩
  exact ⟨some 0,some 1,by intro q; cases q <;> simp; intro u;omega⟩

theorem regular_cube (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → Cluster L y x)
    (M : Fin d → Nat) (bits : ∀ i, M i ≤ 1)
    (s : ∀ x, P x → Shell M x y) (n : Nat) (size : sumI M = 3+n) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 2^n*2 := by
  induction n generalizing y P M with
  | zero =>
    obtain ⟨i,j,k,ij,ik,jk,mem⟩ := chooseThree bits size
    refine small_cap h w y P m ?_ ij ik jk
    intro x p t
    have q := s x p t;unfold slot at q
    rw [←mem];split at q <;> grind
  | succ n ih =>
    obtain ⟨i,mi⟩ := chooseOne bits (by omega)
    obtain ⟨a,b,choices⟩ := two_letters (axis y i)
    let Q (v : Cut) (x : Window d) := P x ∧ axis x i = v
    have one (v) : census 1 1 (fun x => if Q v x then 1 else 0) ≤ 2^n * 2 := by
      refine ih (put y i v) (Q v) ?_ (dropAxis M i) ?_ ?_ (by have := dropped mi;omega)
      · intro x p;refine ⟨(m _ p.1).1,?_⟩
        intro j ne
        by_cases t : i=j
        · subst j;rw [axis_put_self,p.2] at ne;contradiction
        rw [axis_put_other _ _ _ _ t] at ne ⊢
        exact (m _ p.1).2 _ ne
      · intro j;unfold dropAxis;split <;> simp [bits]
      intro x p t
      by_cases q : i=t
      · subst t;simp [slot,dropAxis,axis_put_self,p.2]
      rw [axis_put_other _ _ _ _ q,dropAxis,ite_eq_right (Ne.symm q)]
      exact s _ p.1 _
    have both (x) : (if P x then 1 else 0) ≤
        (if Q a x then 1 else 0) + (if Q b x then 1 else 0) := by
      split
      · rename_i p
        have l := s x p i;rw [slot,ite_eq_left mi] at l
        rcases choices _ l.2.1 l.1 l.2.2 with e|e <;> simp [Q,p,e]
      omega
    have u := census_mono 1 1 both
    rw [census_add] at u
    have := one a;have := one b
    rw [Nat.pow_succ];omega


end Ternary.Active.Refine.Foot.Offset.Front.Purse
