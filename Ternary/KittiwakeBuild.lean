import Ternary.KittiwakePrice

/-! A source display order supplies tickets with the required budget. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


variable {i : Fin (d+1)} {S : Fin (d+1) → Prop} {f : Fin (d+1) → Nat}
  {C : List (Ticket (d+1))}

theorem issue_step (p : FlareCut.Balanced L) (s : State L U S f C) (e : First S f i) :
    ∃ F, Repairs L U i F ∧ Fee L C i F ∧
      State (singles L i) (singles U i) (sub i S) (sub i f) (F ++ route C i none) := by
  have w := costs s.stock e.1
  rw [route_total] at w
  by_cases t : Tri L i
  · refine ⟨[freshRow L U i],?_,?_,with_new p s e⟩
    · intro x h b
      have y := issued p i x h b
      exact ⟨_,List.mem_cons_self,fun j => ⟨_,y,old_window x i none j⟩⟩
    have := reach_tri t
    have u : live L≤1 := by unfold live;split <;> decide
    unfold Fee
    rw [List.length_singleton];omega
  refine ⟨[],?_,?_,continued s (child_free L i) (pull_free L U i) none⟩
  · exact fun x h b => (t (loss p i x h b).1).elim
  have := reach_base L i
  unfold Fee
  rw [List.length_nil];omega

theorem construct {S : Fin d → Prop} {f : Fin d → Nat} {C : List (Ticket d)}
    (p : FlareCut.Balanced A) (s : State A M S f C) : Tree A M C := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [Tree]
    by_cases t : ∃ i, S i
    · obtain ⟨i,a,b⟩ := least _ f t
      obtain ⟨F,r,c,g⟩ := issue_step p s (i:=i) ⟨a,b⟩
      exact Or.inr ⟨i,F,r,c,
        fun v => ih (LimeProfile.fixed p i v)
          (continued s (child_fixed A i v) (pull_letter A M i v) (some v)),
        ih (LimeFree.evenSingles p i) g⟩
    exact Or.inl ⟨fun j q => t ⟨j,s.mixed _ q⟩,
      fun _ m j => s.stock.pure _ m j (fun q => t ⟨j,q⟩)⟩

theorem start {f : Fin d → Nat} (p : FlareCut.Balanced A)
    (g : OrderOK A M (Solo A) f) : Tree A M [] :=
  construct (S:=Solo A) (f:=f) p ⟨fun _ h => h,g,
    ⟨by simp,by simp,by simp [total]⟩,by simp [Links]⟩

end Ternary.Kittiwake
