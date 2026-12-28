import Ternary.HamerkopRich

/-! One common obstruction with seven projections and no closed team. -/
namespace Ternary.Hamerkop
open Lower Chart
set_option maxHeartbeats 2740000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake Silvereye
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

/-- One common nonempty set simultaneously forbids every three-ticket
binary cut and every closed nonempty team. -/
def Stalled (A M : List (Box d)) (S : Fin d → Prop) :=
  (∃ i, S i) ∧ (∀ i, S i → Rich A i) ∧ (∀ i, S i → ¬Three A M S i) ∧
  ∀ G : Fin d → Prop, (∃ i, S i ∧ G i) → ∃ i, S i ∧ G i ∧ ¬Aimed A M S G i

theorem stall (h : ¬Play A M (Rich A)) : ∃ S, Stalled A M S := by
  apply Classical.byContradiction;intro no
  apply h
  intro S s e
  apply Classical.byContradiction;intro b
  apply no
  refine ⟨S,e,s,fun i y u => b (.inl ⟨i,y,u⟩),?_⟩
  intro G t
  apply Classical.byContradiction;intro k
  exact b (.inr ⟨G,t,fun i y z => Classical.byContradiction
    (fun n => k ⟨i,y,z,n⟩)⟩)

theorem violation (h : Mixed A M) (b : A.length+M.length<2^d+live A) :
    ∃ S, Stalled A M S := stall (fun r => Nat.not_le_of_lt b (mixed_bound h r))

theorem necessary (h : Double A) (b : A.length≤2^d) :
    ∃ S, Stalled A [] S := stall (fun r => Nat.not_lt_of_ge b (double_bound h r))

theorem rejects_pair (o : Stalled A M S) : ∃ i, S i ∧ ¬Tandem A M S i := by
  obtain ⟨i,e,_,b⟩ := o.2.2.2 S (by obtain ⟨i,e⟩ := o.1;exact ⟨i,e,e⟩)
  refine ⟨i,e,?_⟩
  rintro ⟨P,Q,a,c,z⟩
  exact b ⟨P,Q,a,c,fun _ h _ => h,z⟩

theorem also_obstructs (o : Stalled A M S) : Obstructs A M S := by
  refine ⟨o.1,o.2.1,?_⟩
  rintro i hi ⟨P,Q,g,r⟩
  exact o.2.2.1 i hi ⟨P,Q,Q,fun _ h => (g _ h).1,fun _ h => (g _ h).2,
    fun _ h => (g _ h).2,fun x h => (r x h).imp id Or.inl⟩

/-- No six words, even allowing repetition, cover the source projection. -/
theorem not_six {i : Fin d} (o : Stalled A M S) (h : S i)
    (a b c e f g : Window d) :
    ∃ x, Source A M i x ∧ ¬agrees S x a ∧ ¬agrees S x b ∧ ¬agrees S x c ∧
      ¬agrees S x e ∧ ¬agrees S x f ∧ ¬agrees S x g := by
  apply Classical.byContradiction;intro no
  apply o.2.2.1 i h
  refine ⟨twin a b,twin c e,twin f g,fun _ _ => binary_width _ _,
    fun _ _ => binary_width _ _,fun _ _ => binary_width _ _,?_⟩
  intro x w
  by_cases u : agrees S x a ∨ agrees S x b
  · exact .inl (fits_twin u)
  by_cases v : agrees S x c ∨ agrees S x e
  · exact .inr (.inl (fits_twin v))
  apply Or.inr; apply Or.inr; apply fits_twin
  exact Classical.or_iff_not_imp_left.mpr (fun m => Classical.byContradiction (fun n =>
    no ⟨x,w,fun h => u (.inl h),fun h => u (.inr h),fun h => v (.inl h),
      fun h => v (.inr h),m,n⟩))

end Ternary.Hamerkop
