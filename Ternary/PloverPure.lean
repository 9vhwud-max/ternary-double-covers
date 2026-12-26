import Ternary.PloverRegion

/-! Axes with no star mark anywhere on a panel are pairs in every occurrence. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def Clean (L : List (Box d)) (I : List (Fin d)) (v : Window d) (i : Fin d) :=
  ∀ w, shares I v w → axis w i = none → units L w = []

noncomputable def core (L : List (Box d)) (I : List (Fin d)) (v : Window d) := by
  classical
  exact I.filter (fun i => decide (Clean L I v i))

theorem core_iff (L : List (Box d)) (I : List (Fin d)) (v : Window d) (i : Fin d) :
    i∈core L I v ↔ i∈I ∧ Clean L I v i := by simp [core]

theorem core_sub (L : List (Box d)) (I : List (Fin d)) (v : Window d) :
    core L I v ⊆ I := fun i hi => ((core_iff L I v i).mp hi).1

theorem core_nodup (L : List (Box d)) (hn : I.Nodup) (v : Window d) :
    (core L I v).Nodup := by
  have hf (l : List (Fin d)) (hl : l.Nodup) (p : Fin d → Bool) : (l.filter p).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hl
      rw [List.filter_cons]
      split
      · exact List.nodup_cons.mpr ⟨fun h => hx (List.mem_filter.mp h).1,ih ht⟩
      · exact ih ht
  unfold core; exact hf I hn _

theorem core_eq (L : List (Box d)) {v : Window d} (hv : shares I c v) :
    core L I v = core L I c := by
  classical
  have ht (i : Fin d) : Clean L I v i = Clean L I c i := propext
    ⟨fun f w h => f w (hv.symm.trans h),fun g w h => g w (hv.trans h)⟩
  unfold core
  apply List.filter_congr; intro i _
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,ht]

theorem all_pair (L : List (Box d)) (I : List (Fin d)) (c : Window d) :
    Uniform L I c (core L I c) := by
  intro v hv b hb i hi
  obtain ⟨ha,hq⟩ := (core_iff L I c i).mp hi
  obtain ⟨he,hb'⟩ := List.mem_filter.mp hb
  have h := of_decide_eq_true hb'
  cases hl : axis b i with
  | omitOne _ => rfl
  | one z =>
    have hn := hq (put v i none) (hv.update ha _) (axis_put_self v i none)
    obtain ⟨t,hv1,hw⟩ := factor v b i
    have h1 := vol_compatible h i
    rw [h1,h,Nat.one_mul] at hv1
    have h0 : ∀ z, overlap none (.one z) = 1 := by decide
    have h2 : vol (put v i none) b=1 := by rw [hw,hl,h0,Nat.one_mul,←hv1]
    have := recorded he h2
    rw [hn] at this; contradiction

def panelRank (I : List (Fin d)) (b : Box d) := total I (fun i => isPair (axis b i))
def priceAt (L : List (Box d)) (I : List (Fin d)) (v : Window d) :=
  total (units L v) (panelRank I)

theorem filter_mass {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    total (l.filter p) f ≤ total l f := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons,total_cons]
    split
    · rw [total_cons]; omega
    · omega

theorem rank_bill (L : List (Box d)) (I : List (Fin d)) (v : Window d) :
    (core L I v).length * countAt L v ≤ priceAt L I v := by
  have ht (b : Box d) (hb : b∈units L v) : (core L I v).length ≤ panelRank I b := by
    have h : total (core L I v) (fun i => isPair (axis b i)) =
        total (core L I v) (fun _ => 1) := by
      unfold total
      apply congrArg List.sum
      exact List.map_congr_left (fun i hi => all_pair L I v v (same I v) b hb i hi)
    rw [total_const,Nat.one_mul] at h
    rw [←h]; unfold core panelRank
    exact filter_mass _ _ _
  have hh := total_le _ _ _ ht
  rw [total_const] at hh
  exact hh

end Ternary.Plover
