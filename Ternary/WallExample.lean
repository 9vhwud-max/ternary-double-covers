import Ternary.WallMask
import Ternary.WallTrace
import Ternary.WallSeed

/-! The two difficult fractions really can be one, even for a terminal
five-axis SCC. This is not a small cover. -/
namespace Ternary.Active.Refine.Cascade.Wall
open Chart Lower Foot.Mixed
open scoped Classical

private theorem leading (p : Point 5) :
    field cover 0 (none,pointWindow p) % 2 = 1 ↔ binPt p := by
  have m := Corner.line_mod «exact» (none,pointWindow p) 0
  have h (a : Fin 3) : count cover (some a,pointWindow p) = 2 :=
    (point_count cover (a,p)).trans («exact» (a,p))
  have t : count cover (none,pointWindow p) = (if blankPt p then 0 else 2) := by
    rw [cover,completion_star,point_count,core_tally]
  change (count cover (none,pointWindow p) +
    (count cover (some 0,pointWindow p) + count cover (some 1,pointWindow p) +
      count cover (some 2,pointWindow p))) % 4 = _ at m
  rw [h,h,h,t] at m
  change _ ↔ blankPt p
  by_cases b : blankPt p
  · rw [ite_eq_left b] at m
    exact ⟨fun _ => b, fun _ => by omega⟩
  · rw [ite_eq_right b] at m
    exact ⟨fun o => by exfalso; omega,fun t => (b t).elim⟩

theorem exterior (u : Cut) (x : Window 5) : field cover 0 (u,x) % 2 = 1 ↔ inside x := by
  have e : field cover 0 (u,x) = field cover 0 (none,x) := field_self cover (none,x) 0 u
  rw [e]
  exact binary_lift (fun y => field cover 0 (none,y))
    (fun y j => field_line cover (none,y) 0 j.succ (Ne.symm (Fin.succ_ne_zero j))) leading x

theorem pattern (u : Cut) (x : Window 5) : Y cover ext (u,x) = 0 ↔ inside x := by
  have v : (∃ k, ext k ∧ field cover k (u,x) % 2 = 1) ↔ inside x := by
    constructor
    · rintro ⟨k,g,o⟩
      change k=0 at g; subst k
      exact (exterior u x).mp o
    exact fun h => ⟨0,rfl,(exterior u x).mpr h⟩
  simp only [Y,active,v]
  split <;> simp_all

private theorem silent (u : Cut) (x : Window 5) (j : Fin 5) (p : inside x) :
    field cover j.succ (u,x) % 2 = 0 := by
  obtain ⟨q,b,rfl⟩ := ordinary_of_bin x p
  rw [internal]
  exact quiet q b j

theorem sink (i j) (a : ¬ext i) (b : ext j) : ¬ changes cover i j := by
  change j=0 at b; subst j
  cases i using Fin.cases with
  | zero => exact False.elim (a rfl)
  | succ i =>
    rintro ⟨⟨u,x⟩,v,g,o⟩
    have m : field cover i.succ (u,put x i v) % 2 = 1 :=
      (congrArg (fun n => n % 2) (field_self cover (u,x) i.succ v)).trans g
    have n (z : Window 5) (q : field cover i.succ (u,z) % 2 = 1) :
        field cover 0 (u,z) % 2 = 0 := by
      have t : field cover 0 (u,z) % 2 ≠ 1 := by
        intro h
        have := silent u z i ((exterior u z).mp h)
        omega
      omega
    exact o ((n _ m).trans (n _ g).symm)

theorem isolated (j : Fin 6) (p : Path cover 0 j) : j = 0 := by
  induction p with
  | nil => rfl
  | @step j k _ e ih =>
    subst j
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      obtain ⟨⟨u,x⟩,v,_,b⟩ := e
      exact False.elim (b ((internal v x k).trans (internal u x k).symm))

theorem component_sizes :
    sumI (component cover 0) = 1 ∧ ∀ i : Fin 5, sumI (component cover i.succ) = 5 := by
  have eq (k) : component cover 0 k = (if k=0 then 1 else 0) := by
    by_cases a : k=0
    · subst k; simp [component,Path.nil]
    have no : ¬Path cover 0 k := fun p => a (isolated k p)
    simp [component,a,no]
  constructor
  · rw [funext eq,sumI_delta]
  intro i
  have p (i j : Fin 5) : Path cover i.succ j.succ := by
    by_cases e : i=j
    · subst j; exact .nil _
    exact .step (.nil _) (arrows i j e)
  have z : component cover i.succ 0 = 0 :=
    ite_eq_right fun e => Fin.succ_ne_zero _ (isolated _ e.2)
  have t (j : Fin 5) : component cover i.succ j.succ = 1 := ite_eq_left ⟨p i j,p j i⟩
  rw [sumI,z,funext t]
  rfl

theorem obstruction :
    Double cover ∧ cover.length = 910 ∧ Five cover ∧ size ext = 5 ∧
    (∀ i j, ¬ext i → ext j → ¬changes cover i j) ∧
    (∀ i, ext i → sumI (band cover ext i) ≤ 4) ∧
    census 1 1 (Y cover ext) = 3968 ∧ census 1 1 (difficult cover ext) = 3968 ∧
    census 1 1 (Pair.rest cover ext) = 3968 := by
  have a : Five cover := rankFive (fun j x u v => (internal u x j).trans (internal v x j).symm)
  have w (i) (b : ext i) : sumI (band cover ext i) ≤ 4 := by
    change i=0 at b; subst i
    have e (j) : band cover ext 0 j ≤ component cover 0 j := by unfold band; split <;> omega
    have := sumI_mono e
    rw [component_sizes.1] at this
    omega
  have z : size ext = 5 := by
    simp [size,ext,sumI]
  exact ⟨«exact»,size_cover,a,z,sink,w,volume pattern,
    by rw [hard_all pattern,volume pattern],by rw [rest_all pattern,volume pattern]⟩

end Ternary.Active.Refine.Cascade.Wall
