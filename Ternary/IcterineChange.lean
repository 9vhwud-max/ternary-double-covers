import Ternary.IcterineTwin

/-! A pair of occurrences which disagree only on a prescribed axis. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Change (A : List (Box d)) (i : Fin d) :=
  ∃ b∈A, ∃ c∈A, axis b i≠axis c i ∧ ∀ j, j≠i → axis b j=axis c j

theorem change_of_tri (p : FlareCut.Balanced A) (s : A.length≤4) (m : Tri A j) :
    Change A j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have cheap : ∃ a, (restrictList A j a).length≤2 := by
      have h := NovaCover.lengths A j
      simp only [sum3] at h
      by_cases a : (restrictList A j 0).length≤2
      · exact ⟨_,a⟩
      by_cases b : (restrictList A j 1).length≤2
      · exact ⟨_,b⟩
      exact ⟨2,by omega⟩
    obtain ⟨a,ha⟩ := cheap
    have two : ∀ v : Fin 3, ∃ u w, u≠w ∧ (Side.omitOne u).hit v=1 ∧
        (Side.omitOne w).hit v=1 := by decide +kernel
    obtain ⟨u,w,ne,hu,hw⟩ := two a
    obtain ⟨b,hb,eb⟩ := m u
    obtain ⟨c,hc,ec⟩ := m w
    have he := twin (LimeProfile.fixed p j a) ha (letter_mem hb (by rw [eb];exact hu))
      (letter_mem hc (by rw [ec];exact hw))
    refine ⟨b,hb,c,hc,by simp [eb,ec,ne],?_⟩
    intro k hk
    obtain ⟨l,rfl⟩ := old_onto j k hk
    rw [←old_box,←old_box,he]

theorem other_sides (s : Side) :
    ∃ u v, u≠v ∧ Side.omitOne u≠s ∧ Side.omitOne v≠s := by
  cases s <;> rename_i a <;> revert a <;> decide +kernel

end Ternary.Icterine
