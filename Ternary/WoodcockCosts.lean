import Ternary.WoodcockAll

/-! Sum the individual sharp prices and keep all the small-group credits. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open Flycatcher Greylag
variable {V : List (List (Box d))}

def score (V : List (List (Box d))) := total V (fun C => peak C.length)
def count13 (V : List (List (Box d))) := total V (fun C => if C.length=13 then 1 else 0)
def credit (V : List (List (Box d))) := total V (fun C => 16*C.length-peak C.length)

theorem costs (s : ∀ C∈V, C.length≤13) :
    score V+credit V=16*V.flatten.length+4*count13 V ∧
    13*count13 V≤V.flatten.length := by
  induction V with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons C V ih =>
    have v := ih (fun L m => s L (List.mem_cons_of_mem C m))
    have b : ∀ n : Fin 14, peak n.val+(16*n.val-peak n.val)=
        16*n.val+4*(if n.val=13 then 1 else 0) ∧
        13*(if n.val=13 then 1 else 0)≤n.val := by decide +kernel
    have u := b ⟨C.length,Nat.lt_succ_of_le (s C List.mem_cons_self)⟩
    simp only [score,credit,count13,total_cons,List.flatten_cons,List.length_append] at v u ⊢
    omega

theorem grouped (g : ∀ C∈V, Twice C) (s : ∀ C∈V, C.length≤13) :
    16*total V CometCore.weight ≤ 2^d*score V := by
  induction V with
  | nil => simp [score,total]
  | cons C V ih =>
    have v := ih (fun L m => g L (List.mem_cons_of_mem C m))
      (fun L m => s L (List.mem_cons_of_mem C m))
    have u := all_prices d C (g _ List.mem_cons_self) (s _ List.mem_cons_self)
    simp only [score,total_cons,Nat.mul_add] at v ⊢
    omega

theorem weighted (h : Mixed V.flatten M) (g : Solid V) (s : ∀ C∈V, C.length≤13) :
    16*2^d ≤ score V+16*M.length := by
  have q := full_count _ (all_paid h g)
  rw [mass_count] at q
  have z := grouped (fun _ m => all_twice h g m) s
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 16,Nat.mul_left_comm (2^d) 16]
  omega

end Ternary.Woodcock
