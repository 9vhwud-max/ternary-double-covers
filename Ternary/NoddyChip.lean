import Ternary.NoddySelect

/-! Small surplus for an occupied list which has a pair on every axis. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- Singleton classes of distinct coordinates are disjoint as occurrence sets. -/
def Apart (A : List (Box d)) := ∀ j, Separate A (Solo A) j

def BroadList (A : List (Box d)) :=
  A≠[] ∧ ∀ j : Fin d, ∃ b∈A, ∃ v, axis b j=.omitOne v

noncomputable def chip (A : List (Box d)) :=
  if A=[] then 0 else if Pairs A then 16 else if BroadList A then 9 else 8

theorem minimum_chip (A : List (Box d)) : 8*live A ≤ chip A := by
  unfold chip live
  simp only [List.length_eq_zero_iff]
  repeat' first | omega | split

theorem chip_pure (h : Pairs A) : chip A=16*live A := by
  unfold chip live
  rw [ite_eq_left h]
  by_cases e : A=[]
  · simp [e]
  simp [e]

theorem broad_chip (h : BroadList A) : 9≤chip A := by
  unfold chip
  rw [ite_eq_right h.1,ite_eq_left h]
  split <;> decide

theorem apart_child (a : Apart L) (c : Child L i A) : Apart A := by
  intro j
  apply separate_frame (child_frame c)
  intro b hb x y hy
  obtain ⟨k,hk,rfl⟩ := hy
  exact a _ _ hb x _ (solo_old c hk)

theorem have_pair (a : Apart A) (b) (m : b∈A) {x} (e : ∃ v, axis b x=.one v)
    (q : j≠x) : ∃ v, axis b j=.omitOne v := by
  cases h : axis b j with
  | omitOne v => exact ⟨v,rfl⟩
  | one v =>
    exact (a x b m e j ⟨b,m,v,h⟩ q ⟨v,h⟩).elim

theorem broad_of_two (a : Apart A) (hj : Solo A j) (hk : Solo A k) (e : j≠k) :
    BroadList A := by
  obtain ⟨b,m,t⟩ := hj
  obtain ⟨c,n,u⟩ := hk
  refine ⟨List.ne_nil_of_mem m,fun i => ?_⟩
  by_cases z : i=j
  · exact ⟨c,n,have_pair a _ n u (z.symm ▸ e)⟩
  exact ⟨b,m,have_pair a _ m t z⟩

end Ternary.Noddy
