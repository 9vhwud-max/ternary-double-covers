import Ternary.NovaPointJoint

/-! Deleting an axis on which all occurrences have the same singleton
preserves multiplicities on the active slice and the normalized bit count. -/
namespace Ternary.OpalQuiet
open Lower Chart DawnMix CometCore KiteCore
set_option maxHeartbeats 2200000
variable {d : Nat}

def Shape (A : List (Box d)) :=
  ∀ i, (∀ b ∈ A, ∃ v, axis b i=.omitOne v) ∨ (∃ v, ∀ b ∈ A, axis b i=.one v)

private theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,t⟩ := ih i j
        exact ⟨k.succ,fun b => t b.2⟩

private theorem child {A : List (Box (d+1))} (a : Shape A) (i : Fin (d+1)) :
    Shape (Iris.erase A i) := by
  intro j
  obtain ⟨k,t⟩ := lift i j
  rcases a k with p|⟨v,p⟩
  · left;intro b m
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    rw [t];exact p c h
  right;refine ⟨v,?_⟩;intro b m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  rw [t];exact p c h

private theorem traceVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) (u : Cut) :
    vol (extendAt x i u) b = overlap u (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j u) b.2 =
        overlap u (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem strip {A : List (Box (d+1))} (p : Twice A) (i : Fin (d+1)) (v : Fin 3)
    (t : ∀ b ∈ A, axis b i=.one v) :
    Twice (Iris.erase A i) ∧ CometCore.weight A = 2*CometCore.weight (Iris.erase A i) := by
  have q : ¬Changes A i := by
    rintro ⟨x,b,mb,c,mc,_,_,k⟩
    exact k ((t b mb).trans (t c mc).symm)
  have e : bucket A i (.one v) = Iris.erase A i := by
    unfold bucket Iris.erase
    rw [List.filter_eq_self.mpr (show ∀ b ∈ A, decide (axis b i=.one v)=true from
      fun b m => by simp [t b m])]
  have h := classTwice p q (.one v)
  rw [e] at h
  refine ⟨h,?_⟩
  have z (x : Window d) (u : Cut) :
      total A (vol (extendAt x i u)) =
        overlap u (.one v) * total (Iris.erase A i) (vol x) := by
    clear p q e h
    induction A with
    | nil => simp [Iris.erase]
    | cons b L ih =>
      have l := fun c m => t c (List.mem_cons_of_mem b m)
      have k := t b List.mem_cons_self
      simp only [Iris.erase,List.map_cons,total_cons,traceVol,k,Nat.mul_add]
      congr 1
      exact ih l
  unfold CometCore.weight
  rw [Iris.lineCensus i,←census_mul]
  apply congrArg (census 1 1)
  funext x
  simp only [bit,z]
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    simp [overlap,Side.hit] <;> omega

theorem thin {A : List (Box d)} (p : Twice A) (s : A.length=15) (a : Shape A) :
    CometCore.weight A < 17*2^d := by
  induction d with
  | zero =>
    have z := LimeChecker.bound (A:=A) (fun t => by have := p t;omega) (fun i => Fin.elim0 i)
    omega
  | succ d ih =>
    by_cases u : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v
    · have e := NovaPoint.estimate (A:=A) (fun t => by have := p t;omega) u
      have r := NovaPoint.joint p u
      rw [s] at r e
      have := Nat.two_pow_pos (d+1)
      omega
    obtain ⟨i,v,t⟩ : ∃ i v, ∀ b ∈ A, axis b i=.one v := by
      apply Classical.byContradiction;intro no
      exact u fun i => (a i).resolve_right (fun z => no ⟨i,z⟩)
    obtain ⟨q,z⟩ := strip p i v t
    have r := ih q (by simp [Iris.erase,s]) (child a i)
    rw [z,Nat.pow_succ];omega

end Ternary.OpalQuiet
