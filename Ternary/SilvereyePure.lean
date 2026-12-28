import Ternary.SilvereyeSelect

/-! Stack termination after the last mixed coordinate vanishes. -/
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

def PureAxes (A : List (Box d)) := ∀ j, ¬Solo A j

theorem no_star (p : FlareCut.Balanced L) (s : PureAxes L) (i : Fin (d+1)) :
    Repairs L U i [points d] := by
  intro x a b
  have y := issued p i x a b
  refine ⟨_,List.mem_cons_self,?_⟩
  intro j e
  have w : display L U i (old i j) none := ⟨_,y,(old_window x i none j).trans e⟩
  exact s _ (star_solo p w (Ne.symm (old_ne i j)))

theorem empty_issue (p : FlareCut.Balanced L) (t : ¬Tri L i) : Repairs L U i [] :=
  fun x h b => False.elim (t (loss p i x h b).1)

theorem point_issue (p : FlareCut.Balanced L) (s : PureAxes L)
    (h : Stack D) (j : Fin (d+1)) (b : BinaryAt D.tail j) :
    ∃ F, Repairs L U j F ∧ Fee L D j F ∧ Stack (F ++ route D j none) := by
  have w := head_price h b
  have r := stack_route h j none
  by_cases t : Tri L j
  · refine ⟨[points d],no_star p s j,?_,new_points r⟩
    have := reach_tri t
    have u : live L≤1 := by unfold live;split <;> decide
    unfold Fee
    rw [List.length_singleton];omega
  refine ⟨[],empty_issue p t,?_,r⟩
  have := reach_base L j
  unfold Fee
  rw [List.length_nil];omega

/-- An arbitrary number of tickets costs only its length when the
three-letter coordinate sets are nested, even on a pure terminal node. -/
theorem pure_price (p : FlareCut.Balanced A) (s : PureAxes A)
    (q : Stack C) (h : Financed A M C) : Enough A M C.length := by
  induction d with
  | zero => exact Kittiwake.finish p ⟨s,fun _ _ j => Fin.elim0 j⟩ h
  | succ d ih =>
    obtain ⟨E,m,e,k,j,b⟩ := rotate_stack q
    have hf : Financed A M E := by
      intro x
      rcases h x with v|⟨P,hP,ht⟩
      · exact .inl v
      exact .inr ⟨_,m hP,ht⟩
    obtain ⟨F,y,r,g⟩ := point_issue (U:=M) p s k j b
    have ht := close_node r (fun v => ih (LimeProfile.fixed p j v)
      (fun _ a => s _ (solo_old (child_fixed A j v) a)) (stack_route k _ _)
      (letter_funded hf j v))
      (ih (LimeFree.evenSingles p j) (fun _ a => s _ (solo_old (child_free A j) a))
        g (free_funded hf y))
    unfold Enough at ht ⊢
    omega

end Ternary.Silvereye
