import Ternary.FlowGainLift
import Ternary.CarrierLift


/-! The real 408-window deficit has three explicit, disjoint donor
regions. The counts are computed from the physical completion. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode
open scoped Classical

def donor (v : Fin 3) (x : Window 6) :=
  if x.1 = some v then region (none,x.2) else 0

theorem donor_closed (v : Fin 3) : ClosedOn realCover (donor v) := shift_closed v

theorem donor_disjoint (v : Fin 3) (x : Window 6) :
    region x * donor v x = 0 ∧ ∀ w, v ≠ w → donor v x * donor w x = 0 := by
  rcases x with ⟨_|u,y⟩
  · simp [donor]
  constructor
  · simp [region]
  intro w n
  by_cases a : u=v
  · subst u; simp [donor,n]
  simp [donor,a]

private def fillCount : {n : Nat} → (Point n → Nat) → Window n → Nat
  | 0, f, _ => f ()
  | n+1, f, x =>
    let g (i : Fin 3) := fillCount (n:=n) (fun p => f (i,p)) x.2
    match x.1 with
    | none => g 0 + g 1 + g 2
    | some v => g v

private theorem fill_count {n : Nat} (f : Point n → Nat) (x : Window n) :
    count (Wheel.fill f) x = fillCount f x := by
  induction n with
  | zero =>
    change total (Wheel.fill f) (fun b => 1) = f ()
    rw [total_const,Nat.one_mul,Wheel.fill]
    exact List.length_replicate ..
  | succ n ih =>
    have s (i : Fin 3) (L : List (Box n)) :
        count (slab (.one i) L) x = overlap x.1 (.one i) * count L x.2 := by
      induction L with
      | nil => exact (Nat.mul_zero _).symm
      | cons b l t =>
        change (overlap x.1 (.one i) * vol x.2 b) % 2 + count (slab (.one i) l) x =
          overlap x.1 (.one i) * (oddHit x.2 b + count l x.2)
        have bit : overlap x.1 (.one i) = 0 ∨ overlap x.1 (.one i) = 1 := by
          cases e : x.1 <;> simp [overlap,Side.hit] <;> grind
        rw [t]; rcases bit with u|u <;> simp [u,oddHit]
    have q (A B : List (Box (n+1))) : count (A++B) x = count A x + count B x :=
      by simp [count,total]
    rw [Wheel.fill,q,q]
    erw [s 0,s 1,s 2]
    simp only [ih,fillCount]
    cases e : x.1 with
    | none => simp [overlap,Side.hit]
    | some v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [overlap,Side.hit]

set_option maxHeartbeats 12000000 in
theorem blank_marks :
    census 1 1 (fun x : Window 5 => region (none,x) * count (Wheel.fill (blank B)) x) = 120 := by
  have e : blank B = fun p => if fast (pointWindow p) = 0 then 1 else 0 := by
    funext p
    rw [blank,←point_count,count_eq]
  simp only [fill_count,e]
  decide +kernel

end Ternary.Active.Refine.Foot.Mixed
