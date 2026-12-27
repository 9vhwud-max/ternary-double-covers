import Ternary.LyrebirdDrop

/-! An odd contribution survives in a single even part, even when the parts intersect. -/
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


theorem even_split (p : FlareCut.Balanced A) :
    Linked A hit ∨ ∃ B C, A.Perm (B++C) ∧ 0<B.length ∧ 0<C.length ∧ FlareCut.Balanced B ∧ FlareCut.Balanced C := by
  by_cases split : ∃ B C, A.Perm (B++C) ∧ 0<B.length ∧ 0<C.length ∧ FlareCut.Balanced B ∧ FlareCut.Balanced C
  · exact Or.inr split
  left;intro y mb mc
  refine ⟨fun _ => 1,fun t => ?_,?_⟩
  · simp only [comb,Nat.one_mul]
    change tally A t%2=0
    exact p t
  let B := A.filter y
  let C := A.filter (fun b => !y b)
  have f (t) : tally B t = comb A hit (fun b => if y b then 1 else 0) t := by
    unfold B
    clear B C p split mb mc
    induction A with
    | nil => rfl
    | cons b K ih =>
      cases e : y b <;> simp [tally,comb,e] at ih ⊢ <;> rw [ih]
  have z (t) : tally A t = tally B t + tally C t := by
    unfold B C
    clear f B C p split mb mc
    induction A with
    | nil => rfl
    | cons b K ih =>
      cases e : y b <;> simp [tally,e] at ih ⊢ <;> omega
  apply Classical.byContradiction;intro no
  obtain ⟨b,m,e⟩ := mb
  obtain ⟨c,n,u⟩ := mc
  have hb : b ∈ B := List.mem_filter.mpr ⟨m,e⟩
  have hc : c ∈ C := List.mem_filter.mpr ⟨n,by simp [u]⟩
  have pos {L : List (Box d)} {x : Box d} (a : x ∈ L) : 0<L.length := by
    cases L with
    | nil => contradiction
    | cons => simp
  have even (t) : tally B t % 2 = 0 := by
    rw [f]
    exact Classical.byContradiction fun ne => no ⟨t,ne⟩
  apply split
  refine ⟨B,C,(List.filter_append_perm y A).symm,pos hb,pos hc,?_,?_⟩ <;>
    intro t <;> have := p t <;> have := z t <;> have := even t <;> omega


theorem totals {α : Type} {X Y : List α} (p : X.Perm Y) (f : α → Nat) :
    total X f=total Y f := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ i j => exact i.trans j

theorem total_parts {B C : List (Box d)} (p : A.Perm (B++C)) (f : Box d → Nat) :
    total A f=total B f+total C f := by
  rw [totals p];simp [total]

theorem split_signal {B C : List (Box d)} (p : A.Perm (B++C)) (h : Signal A j) :
    Signal B j ∨ Signal C j := by
  obtain ⟨w,e,q,z⟩ := h
  unfold Active.count at q
  rw [total_parts p] at q z
  by_cases t : total B (toll j w)%2=1
  · exact .inl ⟨w,e,by unfold Active.count;omega,t⟩
  exact .inr ⟨w,e,by unfold Active.count;omega,by omega⟩

end Ternary.Lyrebird
