import Ternary.HeronCharge

/-! Switching between ternary and four-symbol sums on the same panel. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

/-- Resample every axis of a list, retaining all four symbols. -/
def sweep : List (Fin d) → Weight d → Weight d
  | [], f => f
  | i::l, f => sweep l (inflate i f)

theorem uniform_step (i : Fin d) (f : Weight d) :
    census 1 1 (inflate i f) = 4*census 1 1 f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census,census,←census_mul]
      apply congrArg
      funext v
      let s := f (none,v)+(f (some 0,v)+f (some 1,v)+f (some 2,v))
      change 1*s+1*(s+s+s) =
        4*(1*f (none,v)+1*(f (some 0,v)+f (some 1,v)+f (some 2,v)))
      unfold s
      omega
    | succ i =>
      have he (a : Cut) : (fun t : Window d => inflate (d:=d+1) i.succ f (a,t)) =
          inflate i (fun t => f (a,t)) := by
        funext t
        rfl
      rw [census,census]
      simp only [Nat.one_mul,census_add,he,ih,Nat.mul_add]

theorem uniform_sweep (J : List (Fin d)) (f : Weight d) :
    census 1 1 (sweep J f) = 4^J.length * census 1 1 f := by
  induction J generalizing f with
  | nil => simp [sweep]
  | cons i l ih =>
    rw [sweep,ih,uniform_step,List.length_cons,Nat.pow_succ,Nat.mul_assoc]

def NoStar (J : List (Fin d)) (f : Weight d) :=
  ∀ v i, i∈J → axis v i=none → f v=0

theorem NoStar.step {f : Weight d} {i : Fin d} (h : NoStar (i::J) f) (hi : i ∉ J) :
    NoStar J (inflate i f) := by
  intro v j hj he
  have e : i ≠ j := by intro eq; exact hi (eq ▸ hj)
  have hz (z : Cut) : f (put v i z)=0 :=
    h _ j (List.mem_cons_of_mem _ hj) ((axis_put_other v i j z e).trans he)
  simp [inflate,sum3,child,hz]

theorem room_step {f : Weight d} {i : Fin d} (hi : i ∉ J) (hs : NoStar (i::J) f)
    (v : Window d) : room (i::J) f v = room J (inflate i f) v := by
  have hn : i.val ∉ names J := fun h => hi ((mem_names i).mp h)
  have he (x : Row) (z : Fin 3) :
      stamp J v (FiberPair.put x i.val z) = stamp J v x := by
    apply stamp_eq
    intro n hh
    simp [FiberPair.put,show i.val≠n from fun eq => hn (eq ▸ hh)]
  have hz (x : Row) : f (put (stamp J v x) i none)=0 :=
    hs _ i List.mem_cons_self (axis_put_self _ _ _)
  unfold room
  rw [show names (i::J)=i.val::names J from rfl,FiberPair.wt_cons _ _ hn]
  simp only [stamp,he,inflate,sum3,hz,Nat.zero_add,FiberPair.wt_add]
  simp only [FiberPair.put,ite_true]

theorem room_eq {f : Weight d} (hj : J.Nodup) (hs : NoStar J f) :
    room J f = sweep J f := by
  induction J generalizing f with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hj
    funext v
    rw [room_step hi hs,ih hl (hs.step hi),sweep]

end Ternary.Heron
