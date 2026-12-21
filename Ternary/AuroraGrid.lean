import Ternary.AuroraAxis

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat}

abbrev Bands (d : Nat) := List (Band d)
def Good (A : Bands d) :=
  (∀ M ∈ A, (∀ i, M i ≤ 1) ∧ sumI M = 5) ∧
  A.Pairwise (fun M N => ∀ j, M j = 1 → N j = 0)

def zone (A : Bands d) (x : Window d) :=
  total A fun M => if hits M x = 0 then 1 else 0

def stars (A : Bands d) (x : Window d) :=
  total A fun M => hits M x

abbrev Table := Nat → Nat → Nat

def value (A : Bands d) (f : Table) (x : Window d) :=
  f (zone A x) (stars A x)

def contract (f : Table) (a b : Nat) :=
  walk4 5 (fun t => f ((if t=0 then 1 else 0)+a) (t+b)) 0

def billOf : Nat → Table → Nat
  | 0,f => f 0 0
  | r+1,f => billOf r (contract f)

theorem outside (A : Bands d) (i : Fin d) (e : ∀ M ∈ A, M i = 0) (x : Window d) (u : Cut) :
    zone A (put x i u) = zone A x ∧ stars A (put x i u) = stars A x := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons M A ih =>
    obtain ⟨s,t⟩ := ih (fun N k => e N (List.mem_cons_of_mem _ k))
    unfold zone at s;unfold stars at t
    simp only [and_self,zone,stars,total_cons,s,t,silent M (e M (List.mem_cons_self ..))]

theorem grid (A : Bands d) (q : Good A) (f : Table) :
    1024^A.length * census 1 1 (value A f) = billOf A.length f * 4^d := by
  induction A generalizing f with
  | nil =>
    have a : value ([] : Bands d) f = fun _ => f 0 0 := by funext x;rfl
    rw [a,census_const];simp [billOf]
  | cons M A ih =>
    have m := q.1 M (List.mem_cons_self ..)
    have c := List.pairwise_cons.mp q.2
    have s : Good A := ⟨fun N e => q.1 N (List.mem_cons_of_mem _ e),c.2⟩
    let g := fun x : Window d => fun t : Nat =>
      f ((if t=0 then 1 else 0) + zone A x) (t + stars A x)
    have h : Frozen M g := by
      intro i a x u
      have b := outside A i (fun N k => c.1 N k i a) x u
      funext t;dsimp [g];rw [b.1,b.2]
    have a : 1024 * census 1 1 (value (M::A) f) =
        census 1 1 (value A (contract f)) := integrate 5 M m.1 m.2 g h
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,a,billOf]
    exact ih s _

end Ternary.Aurora
