import Ternary.KeaTriple

/-! Choose a pair colour of multiplicity one avoiding the matching singleton. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def price (A : List (Box d)) (i : Fin d) (v : Fin 3) :=
  (sideList A i (.one v)).length+pop A i v

theorem all_prices (A : List (Box d)) (j : Fin d) :
    price A j 0+price A j 1+price A j 2=A.length := by
  simp only [price,pop,side_size,←total_plus]
  have r : ∀ s : Side,
      ((if s=.one 0 then 1 else 0)+(if s=.omitOne 0 then 1 else 0))+
      ((if s=.one 1 then 1 else 0)+(if s=.omitOne 1 then 1 else 0))+
      ((if s=.one 2 then 1 else 0)+(if s=.omitOne 2 then 1 else 0))=1 := by
    intro s;cases s <;> rename_i a <;> revert a <;> decide +kernel
  simp only [r,total_const,Nat.one_mul]

theorem cheap_pivot (s : L.length≤5) (g : Tri L i) :
    ∃ v, pop L i v=1 ∧ ∀ a∈L, axis a i≠.one v := by
  have p : ∃ v, price L i v≤1 := by
    have := all_prices L i
    by_cases a : price L i 0≤1
    · exact ⟨0,a⟩
    by_cases b : price L i 1≤1
    · exact ⟨1,b⟩
    exact ⟨2,by omega⟩
  obtain ⟨v,h⟩ := p
  have e : 0<pop L i v := by
    rw [pop_hue]
    exact (LimeProfile.general i g).1 v
  unfold price at h
  refine ⟨v,by omega,?_⟩
  intro b hb u
  have m : b∈sideList L i (.one v) := List.mem_filter.mpr ⟨hb,decide_eq_true u⟩
  have := List.length_pos_iff.mpr (List.ne_nil_of_mem m)
  omega

end Ternary.Kea
