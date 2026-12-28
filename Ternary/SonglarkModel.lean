import Ternary.CisticolaExpense

/-! Named axes containing all mixed positions and a shifted occurrence count. -/
namespace Ternary.Songlark
open Lower Chart
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
structure Model (f : Fin n → Fin d) (A M : List (Box d)) : Prop where
  inj : ∀ i j, f i=f j → i=j
  covers : ∀ k, Solo A k → ∃ i, f i=k
  even : FlareCut.Balanced A
  fills : Fills A M

noncomputable def weight (f : Fin n → Fin d) (A M : List (Box d)) (X : Path (Fin n)) :=
  mass f A X+mass f M X+2^(n-X.length)

noncomputable def toll (f : Fin n → Fin d) (A M : List (Box d)) (X : Path (Fin n)) :=
  weight f A M X-2^(d-X.length)

theorem width {s : List (Fin n)} (r : s.Nodup) : s.length≤n := by
  have q := r.length_le_of_subset (show s ⊆ List.finRange n from fun a _ => by simp)
  simpa using q

theorem fits (q : Model f A M) : n≤d := by
  have r := width ((injective_map f q.inj _).mpr (List.nodup_finRange n))
  simpa using r

theorem length_le (r : Valid X) : X.length≤n := by
  simpa using width r

theorem can_grow (h : X.length<n) : ∃ i, Free X i := by
  apply Classical.byContradiction;intro y
  have z : List.finRange n ⊆ X.map Prod.fst :=
    fun i _ => Classical.byContradiction (fun e => y ⟨i,e⟩)
  have a := (List.nodup_finRange n).length_le_of_subset z
  simp at a;omega

theorem finish (q : Model f A M) (r : Valid X) (w : X.length=n) :
    Ends (d-X.length) (mass f A X) (mass f M X) (¬Spark (family f A) X) := by
  apply all_mixed q.even q.fills q.inj r
  intro k z
  obtain ⟨i,e⟩ := q.covers k z
  refine ⟨i,?_,e⟩
  apply Classical.byContradiction;intro b
  have y := length_le (valid_more r (show Free X i from b) none)
  simp [w] at y;omega

theorem binary {a b : Nat} (w : a<b) :
    2^(b-a)=2*2^(b-(a+1)) := by
  rw [show b-a=b-(a+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem taxed (f : Fin n → Fin d) (A M : List (Box d)) (X : Path (Fin n)) (i : Fin n)
    (h : X.length<n) :
    Greylag.four (fun u => weight f A M ((i,u)::X))=2*weight f A M X := by
  simp only [weight,List.length_cons,four_add,mass_sum]
  rw [binary h]
  simp only [Greylag.four]
  omega

end Ternary.Songlark
