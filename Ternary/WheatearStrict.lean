import Ternary.WheatearQuarter

/-! Strictness for an arbitrary scale of surcharges using only the equality cases. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open Flycatcher
variable {V : List (List (Box d))}

theorem totals (c : List (Box d) → Nat) (t : Nat) (V : List (List (Box d))) :
    total V (fun C => t*CometCore.weight C)=t*total V CometCore.weight ∧
    total V (fun C => 2^d*(t*C.length+c C))=2^d*(t*V.flatten.length+total V c) := by
  induction V with
  | nil => simp [total]
  | cons a V ih =>
    rw [total_cons,total_cons,total_cons,total_cons,List.flatten_cons,List.length_append,
      ih.1,ih.2]
    simp [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- A signed strict inequality for arbitrary nonnegative surcharges.
Only groups saturating their own charge need be panels. -/
theorem strict_charge (h : Mixed V.flatten M) (g : Solid V) (x : V.flatten≠[])
    {t : Nat} (pos : 0<t) {c : List (Box d) → Nat}
    (e : ∀ C∈V, t*CometCore.weight C≤2^d*(t*C.length+c C))
    (z : ∀ C∈V, 2^d*(t*C.length+c C)≤t*CometCore.weight C → Panel C) :
    t*2^d<t*(V.flatten.length+M.length)+total V c := by
  have q := full_count _ (all_paid h g)
  rw [mass_count] at q
  have u := total_le V (fun C => t*CometCore.weight C) (fun C => 2^d*(t*C.length+c C)) e
  obtain ⟨w,v⟩ := totals c t V
  rw [w,v] at u
  apply Nat.lt_of_not_ge;intro a
  have b := Nat.mul_le_mul_left (2^d) a
  rw [Nat.mul_add t,Nat.mul_add,Nat.mul_add] at b
  have m := Nat.mul_le_mul_left t q
  rw [Nat.mul_add,Nat.mul_left_comm t (2^d) M.length,Nat.mul_left_comm t (2^d) (2^d)] at m
  have j := close_total V (fun C => t*CometCore.weight C)
    (fun C => 2^d*(t*C.length+c C)) e (by rw [w,v,Nat.mul_add];omega)
  have r := no_extra _ (all_paid h g) (by
    rw [mass_count]
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add,Nat.mul_left_comm t (2^d) M.length,Nat.mul_left_comm t (2^d) (2^d)]
    rw [Nat.mul_add] at u;omega)
  obtain ⟨C,o,f⟩ := underweight r (fun C o => z C o (j C o)) (fun _ o => all_twice h g o) x
  have y := j C o
  rw [Nat.mul_add,Nat.mul_left_comm] at y
  have := Nat.mul_lt_mul_of_pos_left f pos
  omega

end Ternary.Wheatear
