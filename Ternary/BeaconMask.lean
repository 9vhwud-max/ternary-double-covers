import Ternary.BeaconAxis

namespace Ternary.Beacon
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Aurora AuroraPay
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {A : Bands d} {b : Box d}

def unmarked (b : Box d) (x : Window d) : Bands d → Nat
  | [] => 1
  | M::A => if 3 ≤ widthOn M b ∧ Aurora.hits M x = 0 then 0 else unmarked b x A

def factor32 (M : Band d) (b : Box d) :=
  if 3 ≤ widthOn M b then 32 - 2^widthOn M b else 32

def avoid : Bands d → Box d → Nat
  | [], _ => 1
  | M::A, b => factor32 M b * avoid A b

def exempt (A : Bands d) (L : List (Box d)) (x : Window d) :=
  total L fun b => oddHit x b * unmarked b x A

theorem binary (b : Box d) (x : Window d) (A : Bands d) : unmarked b x A ≤ 1 := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons M A ih => unfold unmarked;split <;> omega

theorem capExempt (L : List (Box d)) (A : Bands d) (x : Window d) :
    exempt A L x ≤ count L x := by
  apply total_le
  intro b _
  simpa using Nat.mul_le_mul_left (oddHit x b) (binary b x A)

theorem lit {M : Band d} (m : M ∈ A) (p : 3 ≤ widthOn M b)
    (z : Aurora.hits M x = 0) : unmarked b x A = 0 := by
  induction A with
  | nil => contradiction
  | cons N A ih =>
    rw [unmarked]
    rcases List.mem_cons.mp m with rfl|m
    · exact ite_eq_left ⟨p,z⟩
    simp [ih m]

private theorem frozen (A : Bands d) (no : ∀ M ∈ A, M i = 0) (v : Cut) :
    unmarked b (put x i v) A = unmarked b x A := by
  induction A with
  | nil => rfl
  | cons N A ih =>
    have h := ih (fun M m => no M (List.mem_cons_of_mem _ m))
    simp only [unmarked,silent N (no _ (List.mem_cons_self ..)),h]

theorem exactMask (q : Good A) (b : Box d) :
    32^A.length*census 1 1 (fun x => oddHit x b * unmarked b x A) =
      2^d*avoid A b := by
  induction A with
  | nil => simp [unmarked,odd_count,avoid]
  | cons M A ih =>
    have m := q.1 M (List.mem_cons_self ..)
    have c := List.pairwise_cons.mp q.2
    have s : Good A := ⟨fun N e => q.1 N (List.mem_cons_of_mem _ e),c.2⟩
    let g := fun x => unmarked b x A
    have e := blockHit 5 M b m.1 m.2 g (fun i u x v =>
      frozen A (fun N k => c.1 N k i u) v)
    have a : 32 * census 1 1 (fun x => oddHit x b * unmarked b x (M::A)) =
        factor32 M b * census 1 1 (fun x => oddHit x b * g x) := by
      by_cases p : 3 ≤ widthOn M b
      case neg => simp [unmarked,factor32,p,g]
      have z (x) : oddHit x b * unmarked b x (M::A) +
          (if Aurora.hits M x = 0 then oddHit x b * g x else 0) = oddHit x b * g x := by
        by_cases t : Aurora.hits M x = 0 <;> simp [unmarked,p,g,t]
      have y := congrArg (census 1 1) (funext z)
      rw [census_add] at y
      rw [factor32,ite_eq_left p,Nat.sub_mul,←e]
      omega
    change Good A → 32^A.length * census 1 1 (fun x => oddHit x b * g x) = _ at ih
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,a,Nat.mul_left_comm,ih s,avoid,
      Nat.mul_left_comm (factor32 M b)]

theorem exactExempt (q : Good A) (L : List (Box d)) :
    32^A.length*census 1 1 (exempt A L) = 2^d*total L (avoid A) := by
  unfold exempt
  rw [census_total,←total_scale,←total_scale]
  apply congrArg (total L)
  funext b;exact exactMask q b

end Ternary.Beacon
