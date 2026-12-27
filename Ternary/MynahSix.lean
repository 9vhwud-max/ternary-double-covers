import Ternary.MotmotShare

/-! Three pairs of projected occurrences on an expensive column. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Big (A : List (Box d)) (j : Fin d) := ∀ v, 2≤pop A j v

def block (L : List (Box (d+1))) (i : Fin (d+1)) (u : Fin 3) :=
  bucket L i (.omitOne u)

theorem exact_six (n : A.length≤6) (q : Big A j) (v : Fin 3) :
    pop A j v=2 ∧ (sideList A j (.one v)).length=0 := by
  have g := all_prices A j
  unfold Kea.price at g
  have := q 0
  have := q 1
  have := q 2
  have e : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v
  rcases e with rfl|rfl|rfl <;> omega

theorem pairs (n : A.length≤6) (q : Big A j) : Paired A j := by
  intro b m
  cases e : axis b j with
  | omitOne u => exact ⟨u,rfl⟩
  | one v =>
    have f : b∈sideList A j (.one v) := List.mem_filter.mpr ⟨m,decide_eq_true e⟩
    have := List.length_pos_iff.mpr (List.ne_nil_of_mem f)
    have := (exact_six n q v).2
    omega

theorem block_two (n : L.length≤6) (q : Big L i) (v : Fin 3) :
    (block L i v).length=2 := by
  rw [block,LimeFree.hueSize,←pop_hue]
  exact (exact_six n q v).1

theorem block_mem {b} (m : b∈L) {v} (e : axis b i=.omitOne v) :
    shrink b i∈block L i v :=
  List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true e⟩,rfl⟩

theorem block_side {b v} (m : b∈block L i v) :
    ∃ c∈L, axis c i=.omitOne v ∧ shrink c i=b := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  exact ⟨_,(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩

theorem two_entries {α : Type} {T : List α} (h : T.length=2) :
    ∃ a b, T=[a,b] := by
  rcases T with _|⟨a,_|⟨b,T⟩⟩ <;> simp at h
  exact ⟨a,b,by rw [h]⟩

end Ternary.Mynah
