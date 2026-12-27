import Ternary.LyrebirdSplit

/-! The budget for genuinely odd pair directions in any nonempty even list. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


noncomputable def lamp (A : List (Box d)) (i : Fin d) := if Signal A i then 1 else 0
noncomputable def score (A : List (Box d)) := sumI (lamp A)

theorem varying (p : FlareCut.Balanced A) (t : Signal A j) :
    Varies A (fun b => axis (id b) j) := by
  have g := Lyrebird.tri p t
  obtain ⟨a,ha,e⟩ := g 0
  obtain ⟨b,hb,f⟩ := g 1
  exact ⟨a,ha,b,hb,by simp [e,f]⟩

theorem basic (p : FlareCut.Balanced A) : score A≤width A id := by
  apply sumI_mono
  intro i
  unfold lamp
  by_cases z : Signal A i
  · rw [ite_eq_left z,ite_eq_left (varying p z)];omega
  rw [ite_eq_right z];omega

theorem parts {B C : List (Box d)} (p : A.Perm (B++C)) : score A≤score B+score C := by
  unfold score
  rw [←sumI_add]
  apply sumI_mono
  intro i
  unfold lamp
  by_cases t : Signal A i
  · rw [ite_eq_left t]
    rcases split_signal p t with h|h <;> rw [ite_eq_left h] <;> omega
  rw [ite_eq_right t];omega

theorem budget (p : FlareCut.Balanced A) (r : 0<A.length) : score A+2≤A.length := by
  generalize z : A.length = k at r ⊢
  induction k using Nat.strongRecOn generalizing A with
  | ind k ih =>
    rcases even_split p with q|⟨B,C,h,m,n,u,v⟩
    · have g := bonusBound (L:=A) id (by omega) q (fun t => p t)
      have := basic p
      omega
    have a := h.length_eq
    rw [List.length_append] at a
    have := parts h
    have := ih B.length (by omega) u rfl m
    have := ih C.length (by omega) v rfl n
    omega

theorem tight (p : FlareCut.Balanced A) (s : A.length≤score A+3) :
    Linked A hit := by
  rcases even_split p with q|⟨B,C,h,m,n,u,v⟩
  · exact q
  have a := h.length_eq
  rw [List.length_append] at a
  have := parts h
  have := budget u m
  have := budget v n
  omega

end Ternary.Lyrebird
