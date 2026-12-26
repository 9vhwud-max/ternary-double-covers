import Ternary.HoopoeBound

/-! Letters and free projections in an arbitrary coordinate order. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {b : Box (d+1)} {i : Fin (d+1)} {u : Fin 3}

theorem old_onto (i k : Fin (d+1)) (h : k≠i) : ∃ j, old i j=k := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => contradiction
      | succ k => exact ⟨k,rfl⟩
    | succ i =>
      cases k using Fin.cases with
      | zero => exact ⟨0,rfl⟩
      | succ k =>
        obtain ⟨j,e⟩ := ih i k (by intro e;subst k;contradiction)
        exact ⟨j.succ,congrArg Fin.succ e⟩

theorem letter_mem (m : b∈L) (e : (axis b i).hit u=1) :
    shrink b i ∈ restrictList L i u :=
  List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨m,by simp [e]⟩,rfl⟩

theorem free_mem (m : b∈L) (e : axis b i=.one u) :
    shrink b i ∈ singles L i := by
  have he : HaloAxis.flag i b=1 := by
    unfold HaloAxis.flag
    rw [e,show DawnMix.size (.one u)=1 from side_mass _]
  exact List.mem_flatMap.mpr ⟨b,m,by rw [he];simp⟩

theorem reach_one (m : b∈L) (i : Fin (d+1)) :
    ∀ t, shows t (axis b i) ≤
      match t with
      | some v => live (restrictList L i v)
      | none => live (singles L i) := by
  intro t
  cases t with
  | some v =>
    change (axis b i).hit v%2 ≤ live _
    by_cases e : (axis b i).hit v=1
    · have := List.length_pos_of_mem (letter_mem m e)
      unfold live;split <;> omega
    have h : (axis b i).hit v=0 ∨ (axis b i).hit v=1 := by
      cases axis b i <;> simp only [Side.hit] <;> split <;> simp
    omega
  | none =>
    change shows none _ ≤ live _
    cases e : axis b i with
    | one r =>
      have := List.length_pos_of_mem (free_mem m e)
      have g : ∀ r, shows none (.one r)=1 := by decide
      rw [g];unfold live;split <;> omega
    | omitOne r =>
      have g : ∀ r, shows none (.omitOne r)=0 := by decide
      rw [g];exact Nat.zero_le _

end Ternary.Jackdaw
