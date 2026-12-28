import Ternary.GreenshankGroup

/-! A joint base case for arbitrary even point multiplicities. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {A : List (List (Box d))} {V : List (List (Box (d+1)))}

theorem flag_le (A : List (List (Box d))) : live A.flatten ≤ total A height := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons C A ih =>
    have h := height_live C
    rw [total_cons,List.flatten_cons]
    unfold live at *
    rw [List.length_append]
    split <;> split at h <;> split at ih <;> omega

theorem nil_heights (e : A.flatten=[]) : total A height=0 := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    simp only [List.flatten_cons,List.append_eq_nil_iff] at e
    have h : height C=0 := by
      obtain ⟨x,k⟩ := top_hit (peakAt C)
      rw [height,k,e.1]
      simp [peakAt,live,tally]
    rw [total_cons,h,ih e.2]

theorem base_price (A : List (List (Box 0))) (r : regular A) :
    2*total A height = total A List.length := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    have k := ih (fun c h => r _ (List.mem_cons_of_mem C h))
    have a : tally C ()=C.length := by
      change total C (fun _ => 1) = C.length
      rw [total_const,Nat.one_mul]
    have e := Rosefinch.at_point (r _ List.mem_cons_self).1 ()
    rw [a] at e
    have g : 2*height C=C.length := by
      change 2*peakAt C ()=_
      unfold peakAt live
      rw [a]
      split <;> omega
    rw [total_cons,total_cons,Nat.mul_add,g,k]

theorem pure_lists (p : ∀ C∈V, Pure C) (u : Cut) :
    ∀ C∈descend u V, Pure C := by
  intro C hc
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
  exact pure_crop (p _ hb) _

end Ternary.Greenshank
