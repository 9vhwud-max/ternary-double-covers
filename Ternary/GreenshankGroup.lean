import Ternary.GreenshankHeight

/-! The activity flag of the entire family costs just one. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {A : List (List (Box d))} {V : List (List (Box (d+1)))}

theorem flat_cut (V : List (List (Box (d+1)))) (u : Cut) :
    (descend u V).flatten=crop u V.flatten := by
  have add (B P : List (Box (d+1))) : crop u (B++P) = crop u B ++ crop u P := by
    induction B with
    | nil => rfl
    | cons b B ih => simp only [List.cons_append,crop,ih];split <;> rfl
  induction V with
  | nil => rfl
  | cons B V ih =>
    change crop u B ++ (descend u V).flatten=crop u (B++V.flatten)
    rw [ih,add]

theorem flat_toll (V : List (List (Box (d+1)))) :
    2*live V.flatten+toll V ≤ Greylag.four (fun u => live (descend u V).flatten) := by
  simp only [flat_cut]
  apply Nat.le_trans _ (live_single V.flatten)
  have h (k : stable [V.flatten]) : stable V := by
    have f := k V.flatten List.mem_cons_self
    intro C hc a ha b hb
    exact f _ (List.mem_flatten.mpr ⟨_,hc,ha⟩) _ (List.mem_flatten.mpr ⟨_,hc,hb⟩)
  unfold toll
  split <;> split <;> grind

theorem height_push (r : regular V) :
    2*total V height ≤ Greylag.four (fun u => total (descend u V) height) := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons B V ih =>
    have w := ih (fun b h => r _ (List.mem_cons_of_mem B h))
    have p := height_step (r _ List.mem_cons_self).1
    have z (u : Cut) : total (descend u (B::V)) height =
        height (crop u B)+total (descend u V) height := by
      change total (crop u B :: descend u V) height=_
      rw [total_cons]
    simp only [total_cons,z,four_add,Nat.mul_add]
    exact Nat.add_le_add p w

theorem free_drop (p : ∀ C∈V, Pure C) :
    total (descend none V) height=0 ∧ live (descend none V).flatten=0 := by
  induction V with
  | nil => exact ⟨rfl,rfl⟩
  | cons B V ih =>
    obtain ⟨h,g⟩ := ih (fun b m => p _ (List.mem_cons_of_mem B m))
    have q := p _ List.mem_cons_self
    change total (crop none B :: descend none V) height=0 ∧
      live (crop none B ++ (descend none V).flatten)=0
    rw [total_cons,height_drop q,h,star_drop q,List.nil_append]
    exact ⟨rfl,g⟩

end Ternary.Greenshank
