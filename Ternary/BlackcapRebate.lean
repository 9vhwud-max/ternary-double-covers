import Ternary.BlackcapShape

/-! One additional vacant payment on a large sheet, and only for a six-cycle. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider
variable {P G : Map2} {x y : Ink}

theorem fork_witness (h : forkBit P G x y≠0) :
    P x y=0 ∧ horiz P x=2 ∧ vert P y=2 ∧ horiz G x=2 ∧ vert G y=2 := by
  simp [forkBit,bit] at h
  grind

theorem two_rows (hp : Frame P) (hm : 9≤mass2 P) (a b : Ink)
    (ha : horiz P a=2) (hb : horiz P b=2) : a=b := by
  by_cases e : a=b
  · exact e
  obtain ⟨t,ta,tb⟩ := last_ink e
  have h := hp.even
  rw [area,shuffled _ (Ne.symm e) ta (Ne.symm tb)] at h
  have := hp.row t
  omega

theorem two_cols (hp : Frame P) (hm : 9≤mass2 P) (a b : Ink)
    (ha : vert P a=2) (hb : vert P b=2) : a=b := by
  by_cases e : a=b
  · exact e
  obtain ⟨t,ta,tb⟩ := last_ink e
  have h := hp.even
  rw [area_v,shuffled _ (Ne.symm e) ta (Ne.symm tb)] at h
  have := hp.col t
  omega

theorem fork_total (hp : Frame P) (hm : 9≤mass2 P)
    (hg : ParityShape G) (hz : ∀ x y, P x y=0 → G x y=0) :
    area (forkBit P G)≤bit (area G) 6 := by
  by_cases h : ∀ x y, forkBit P G x y=0
  · rw [show forkBit P G=(fun _ _ => 0) from funext (fun a => funext (h a)),area_const]; omega
  simp only [Classical.not_forall] at h
  obtain ⟨a,b,h⟩ := h
  obtain ⟨e,ha,hb,ga,gb⟩ := fork_witness h
  have same : area G=6 := hg.all_rows ga gb (hz _ _ e)
  have unit : area (fun x y => pinAt a x*pinAt b y)=1 := by
    exact (show ∀ i j : Ink, area (fun x y => pinAt i x*pinAt j y)=1 by decide) a b
  rw [same,show bit 6 6=1 from rfl,←unit]
  apply grid_le
  intro x y
  by_cases he : forkBit P G x y=0
  · rw [he]; omega
  have hx := fork_witness he
  rw [two_rows hp hm x a hx.2.1 ha,two_cols hp hm y b hx.2.2.1 hb]
  simpa only [pinAt,ite_true,Nat.one_mul] using fork_cap P G a b

def rebate (q : Nat) : Nat :=
  1044882+206323*q+264302*bit q 6

theorem large_page (hp : Frame P) (hm : 9≤mass2 P)
    (hg : ParityShape G) (hz : ∀ x y, P x y=0 → G x y=0) (Z : Map2) :
    298992*mass2 P+9*base ≤ area (debit (mass2 P) P G Z)+rebate (area G) := by
  have ht := grid_le fun x y => debit_floor hm Z x y (hg.limit x y) (hz x y)
  simp only [area_add,area_scale,area_const,hp.even] at ht
  have := fork_total hp hm hg hz
  unfold rebate
  omega

end Ternary.Blackcap
