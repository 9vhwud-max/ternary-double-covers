import Ternary.CrossNine
import Ternary.WheelLines

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

/-- Tensor with the one-cover {0}, {1,2} on the new first axis. -/
def extend (L : List (Box d)) : List (Box (d+1)) :=
  Mixed.slab (.one 0) L ++ Mixed.slab (.omitOne 0) L

theorem size (L : List (Box d)) : (extend L).length = 2 * L.length := by
  unfold extend Mixed.slab
  erw [List.length_append,List.length_map,List.length_map,Nat.two_mul]

theorem sum_step (L : List (Box d)) (f : Box (d+1) → Nat) :
    total (extend L) f = total L (fun b => f (.one 0,b) + f (.omitOne 0,b)) := by
  rw [total_plus]; unfold extend Mixed.slab total
  erw [List.map_append,List.sum_append,List.map_map,List.map_map]; rfl

theorem exact_step (cov : Double L) : Double (extend L) := by
  rintro ⟨a,x⟩
  change total (extend L) (fun b => hit b (a,x)) = 2
  apply Eq.trans _ (cov x)
  rw [sum_step]
  apply congrArg (total L); funext b
  change (Side.one 0).hit a * hit b x + (Side.omitOne 0).hit a * hit b x = _
  rw [←Nat.add_mul,show (Side.one 0).hit a + (Side.omitOne 0).hit a = 1 by revert a; decide]
  exact Nat.one_mul _

theorem mass_step (L : List (Box d)) (u : Cut) (x : Window d) :
    count (extend L) (u,x) = count L x := by
  unfold count
  rw [sum_step]
  apply congrArg (total L); funext b
  change (overlap u (.one 0)*vol x b)%2 + (overlap u (.omitOne 0)*vol x b)%2 = vol x b%2
  have cases4 : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by cases u <;> simp; omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> simp [overlap,Side.hit] <;> omega

theorem tail_step (L : List (Box d)) (i : Fin d) (u : Cut) (x : Window d) :
    field (extend L) i.succ (u,x) % 2 = field L i x % 2 := by
  have h : field (extend L) i.succ (u,x) =
      (overlap u (.one 0) + overlap u (.omitOne 0)) * field L i x := by
    unfold field
    rw [sum_step,←total_scale]
    apply congrArg (total L); funext b
    rw [Nat.add_mul]; rfl
  have v : (overlap u (.one 0) + overlap u (.omitOne 0)) % 2 = 1 := by
    clear h
    cases u with
    | none => rfl
    | some a => revert a; decide
  rw [h,Nat.mul_mod,v,Nat.one_mul,Nat.mod_mod]

theorem head_clear (cov : Double L) (x : Window (d+1)) :
    field (extend L) 0 x % 2 = 0 := by
  have h : field (extend L) 0 x = total L (vol x.2) := by
    unfold field
    rw [sum_step]; apply congrArg (total L); funext b
    simp [markAt,isPair]
  erw [h,←mass_tally,show tally L = fun _ => 2 from funext cov]
  have := mass_two x.2; omega

theorem bit_step (L : List (Box d)) (i : Fin d) (u : Cut) (x : Window d) :
    bit (extend L) (u,x) i.succ = bit L x i := by
  unfold bit
  change (if field (extend L) i.succ (u,x) % 2 = 1 ∧ count (extend L) (u,put x i none) = 0 ∧ count (extend L) (u,x) ≠ 0 then 1 else 0) = _
  simp only [tail_step,mass_step]

theorem degree (cov : Double L) (u : Cut) (x : Window d) :
    deg (extend L) (u,x) = deg L x := by
  have h : bit (extend L) (u,x) 0 = 0 := by
    unfold bit; split
    · rename_i p; have := head_clear cov (u,x); omega
    rfl
  change bit (extend L) (u,x) 0 + sumI (fun i : Fin d => bit (extend L) (u,x) i.succ) = _
  rw [h,Nat.zero_add]; exact congrArg sumI (funext (fun i => bit_step L i u x))

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
