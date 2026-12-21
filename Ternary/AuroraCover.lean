import Ternary.AuroraGrid

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {A : Bands d} {M : Band d}

def Covers (L : List (Box d)) (A : Bands d) :=
  Good A ∧ ∀ i x, Gold L i x → component L i ∈ A

def Valid (K : Nat) (f : Table) :=
  ∀ a b, K ≤ f a (b+1) + f a b ∧ 6*K ≤ 6*f a (b+1) + 5*f (a+1) b

private theorem pop (q : Good A) (m : M ∈ A) (i : Fin d) (a : M i = 1) :
    ∃ R, A.Perm (M::R) ∧ ∀ N ∈ R, N i = 0 := by
  induction A with
  | nil => contradiction
  | cons N A ih =>
    have c := List.pairwise_cons.mp q.2
    rcases List.mem_cons.mp m with e|b
    · subst N;exact ⟨A,.refl _,fun P k => c.1 P k i a⟩
    obtain ⟨R,t,l⟩ := ih ⟨fun P k => q.1 P (List.mem_cons_of_mem _ k),c.2⟩ b
    refine ⟨N::R,(t.cons N).trans (.swap _ _ _),?_⟩
    intro P k
    rcases List.mem_cons.mp k with e|u
    · subst P
      have no : N i ≠ 1 := fun u => by have := c.1 M b i u;omega
      have := (q.1 N (List.mem_cons_self ..)).1 i;omega
    exact l _ u

private theorem reorder {α : Type} {A B : List α} (e : A.Perm B) (f : α → Nat) :
    total A f = total B f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ a b => exact a.trans b

private theorem clear_iff (i : Fin d) (x : Window d) (v : Fin 3) :
    Surge.Clear L i x ↔ hits (component L i) (put x i (some v)) = 0 := by
  constructor
  · intro h
    have z (j) : (if axis (put x i (some v)) j = none then component L i j else 0) = 0 := by
      by_cases ne : i=j
      · subst j;simp [axis_put_self]
      rw [axis_put_other _ _ _ _ ne]
      by_cases e : component L i j = 1
      · simp [h j ne e]
      have c : component L i j ≤ 1 := by unfold component;split <;> decide
      simp [show component L i j = 0 by omega]
    simp [hits,z,sumI_zero]
  intro h j ne e r
  unfold hits at h
  have t := sumI_ge (fun k => if axis (put x i (some v)) k = none then component L i k else 0) j
  rw [h,axis_put_other _ _ _ _ ne,r,ite_eq_left rfl,e] at t
  omega

noncomputable def voidFee (L : List (Box d)) (A : Bands d) (f : Table) (x : Window d) :=
  if ∃ i, Gold L i x then 0 else value A f x

/-- A whole component is credited once, even at a site on many lines.
No tests on the activation outside each component enter the table. -/
theorem transfer (w : Five L) (q : Covers L A) {K} {f} (v : Valid K f) :
    K*census 1 1 (Junction.bill L) + 6*census 1 1 (voidFee L A f) ≤
      6*census 1 1 (value A f) := by
  let p := fun x => if ∃ i, Gold L i x then value A f x else 0
  have rule (i x) (g : Gold L i x) : ∃ u, (∀ b : Fin 3, p (put x i (some b)) = u) ∧
      6*K ≤ 6*p (put x i none) + (if Surge.Clear L i x then 5*u else 6*u) := by
    let M := component L i
    have a : M i = 1 := by simp [M,component,Path.nil]
    obtain ⟨R,e,no⟩ := pop q.1 (q.2 i x g) i a
    have pt (u) : p (put x i u) =
        f ((if hits M (put x i u)=0 then 1 else 0)+zone R x)
          (hits M (put x i u)+stars R x) := by
      have it : ∃ j, Gold L j (put x i u) := ⟨i,(gold_fixed L i x u).mpr g⟩
      have b := outside R i no x u
      simp only [p,ite_eq_left it,value,zone,stars,reorder e,total_cons]
      unfold zone stars at b;rw [b.1,b.2]
    let n := hits M (put x i (some 0))
    have same (b : Fin 3) : hits M (put x i (some b)) = n :=
      Nat.add_right_cancel ((plusOne M a x b).symm.trans (plusOne M a x 0))
    refine ⟨f ((if n=0 then 1 else 0)+zone R x) (n+stars R x),?_,?_⟩
    · intro b;rw [pt,same]
    rw [pt,plusOne M a x 0]
    have r : Surge.Clear L i x ↔ n=0 := clear_iff i x 0
    have b := v (zone R x) (n+stars R x)
    change 6*K ≤ 6*f ((if n+1=0 then 1 else 0)+zone R x) (n+1+stars R x) + _
    rw [show n+1+stars R x=n+stars R x+1 by omega]
    by_cases c : Surge.Clear L i x
    · simp only [ite_eq_left c,ite_eq_left (r.mp c),Nat.succ_ne_zero,ite_false,
        Nat.one_add,Nat.zero_add]
      exact b.2
    simp only [ite_eq_right c,ite_eq_right (mt r.mpr c),Nat.succ_ne_zero,
      ite_false,Nat.zero_add];omega
  have y (x) : p x + voidFee L A f x = value A f x := by unfold voidFee p;split <;> simp
  have t := congrArg (census 1 1) (funext y)
  rw [census_add] at t
  have := Surge.twoSided w K p rule
  omega

end Ternary.Aurora
