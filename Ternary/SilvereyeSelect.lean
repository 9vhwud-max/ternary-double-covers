import Ternary.SilvereyeStack

/-! Discard repeated leading point tickets before selecting a column. -/
namespace Ternary.Silvereye
open Lower Chart
set_option maxHeartbeats 2730000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

def BinaryAt (C : List (Ticket d)) (i : Fin d) := ∀ P∈C, width (P i)≤2

theorem binary_bill {j : Fin d} (h : BinaryAt C j) :
    total C (fun P => width (P j)) ≤ 2*C.length := by
  have he := total_le C (fun P => width (P j)) (fun _ => 2) h
  rwa [total_const] at he

theorem head_price {j : Fin d} (h : Stack C) (b : BinaryAt C.tail j) :
    total C (fun P => width (P j)) ≤ 2*C.length+1 := by
  cases C with
  | nil => simp [total]
  | cons P C =>
    have t := usual_price h.1 j
    have hv := binary_bill (C:=C) b
    rw [total_cons,List.length_cons];omega

/-- The top two tickets are identical if there is no coordinate
where the second one is binary. Otherwise all tickets below the
top are binary at such a coordinate. -/
theorem rotate_stack (h : Stack D) :
    ∃ E : List (Ticket (d+1)), D ⊆ E ∧ E.length≤D.length ∧ Stack E ∧
      ∃ j, BinaryAt E.tail j := by
  induction D with
  | nil => exact ⟨[],fun _ h => h, Nat.le_refl _,trivial,0,by simp [BinaryAt]⟩
  | cons P D ih =>
    cases D with
    | nil => exact ⟨[P],fun _ h => h,Nat.le_refl _,h,0,by simp [BinaryAt]⟩
    | cons Q D =>
      by_cases t : ∃ j, width (Q j)≤2
      · obtain ⟨j,e⟩ := t
        refine ⟨P::Q::D,fun _ h => h,Nat.le_refl _,h,j,?_⟩
        intro R hR
        rcases List.mem_cons.mp hR with rfl|hR
        · exact e
        rcases h.2.2.2.1 R hR j with k|k
        · exact k
        have := letters_price k
        omega
      have he (j) : ¬width (Q j)≤2 := fun x => t ⟨j,x⟩
      have eq : P=Q := by
        funext j u
        exact propext (((h.2.1 Q List.mem_cons_self j).resolve_left (he j) u).trans
          ((h.2.2.1 j).resolve_left (he j) u).symm)
      obtain ⟨E,m,a,e,k⟩ := ih h.2.2
      refine ⟨E,?_,by rw [List.length_cons];omega,e,k⟩
      subst P
      intro R hR
      apply m
      rcases List.mem_cons.mp hR with rfl|hR
      · exact List.mem_cons_self
      exact hR

end Ternary.Silvereye
