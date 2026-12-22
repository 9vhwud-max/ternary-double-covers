import Ternary.DawnDimRank
import Ternary.EmberLiftCost

/-! The number of coordinates on which a genuine ordinary edge changes
side is controlled by the binary circuit bound, even for many components. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix CometCore DawnDim
open scoped Classical
set_option maxHeartbeats 2400000
variable {d : Nat} {A B M C : List (Box d)}

def Changes (A : List (Box d)) (i : Fin d) :=
  ∃ t, ∃ b ∈ A, ∃ c ∈ A, hit b t=1 ∧ hit c t=1 ∧ axis b i ≠ axis c i

noncomputable def active (A : List (Box d)) (i : Fin d) := if Changes A i then 1 else 0
noncomputable def extent (A : List (Box d)) := sumI (active A)

private theorem positive {b : Box d} {t : Point d} (m : b ∈ A) (h : hit b t=1) :
    1 ≤ tally A t := by
  change 1 ≤ total A (fun a => hit a t)
  induction A with
  | nil => contradiction
  | cons a L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := ih m;omega

private theorem linkOrSplit (p : Twice A) :
    Linked A hit ∨ ∃ B C, A.Perm (B++C) ∧ 0<B.length ∧ 0<C.length ∧ Twice B ∧ Twice C := by
  by_cases split : ∃ B C, A.Perm (B++C) ∧ 0<B.length ∧ 0<C.length ∧ Twice B ∧ Twice C
  · exact Or.inr split
  left;intro y mb mc
  refine ⟨fun _ => 1,fun t => ?_,?_⟩
  · simp only [comb,Nat.one_mul]
    change tally A t%2=0
    have := p t;omega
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

theorem tallyPerm (p : A.Perm B) (t : Point d) : tally A t=tally B t := by
  induction p with
  | nil => rfl
  | cons => simp [tally] at *;omega
  | swap => simp [tally];omega
  | trans _ _ i j => exact i.trans j

private theorem splitBound (h : Twice A) (p : A.Perm (B++C)) (u : Twice B) (v : Twice C) :
    extent A ≤ extent B+extent C := by
  unfold extent;rw [←sumI_add];apply sumI_mono;intro i
  unfold active
  by_cases a : Changes A i
  · rcases a with ⟨t,b,m,c,n,x,y,z⟩
    have e : tally A t = tally B t + tally C t := by
      rw [tallyPerm p,Cycle.count_join]
    have := h t; have := u t; have := v t
    rcases List.mem_append.mp (p.mem_iff.mp m) with m|m <;>
      rcases List.mem_append.mp (p.mem_iff.mp n) with n|n
    · have r : Changes B i := ⟨t,b,m,c,n,x,y,z⟩
      rw [ite_eq_left r];split <;> omega
    · have := positive m x;have := positive n y;omega
    · have := positive m x;have := positive n y;omega
    · have r : Changes C i := ⟨t,b,m,c,n,x,y,z⟩
      rw [ite_eq_left r];split <;> omega
  rw [ite_eq_right a];omega

theorem bound (p : Twice A) (nz : 0<A.length) : extent A+2 ≤ A.length := by
  generalize z : A.length = k at nz ⊢
  induction k using Nat.strongRecOn generalizing A with
  | ind k ih =>
    rcases linkOrSplit p with q|⟨B,C,w,m,n,u,v⟩
    · have t := circuitBound (L:=A) id (by omega) q (fun x => by
        change tally A x%2=0;have := p x;omega)
      have : extent A ≤ width A id := by
        apply sumI_mono;intro i
        unfold active
        by_cases a : Changes A i
        · obtain ⟨_,b,k,c,l,_,_,z⟩ := a
          have r : Varies A (fun b => axis (id b) i) := ⟨b,k,c,l,z⟩
          rw [ite_eq_left r];split <;> omega
        rw [ite_eq_right a];omega
      omega
    have a := w.length_eq
    rw [List.length_append] at a
    have := splitBound p w u v
    have := ih B.length (by omega) u rfl m
    have := ih C.length (by omega) v rfl n
    omega

end Ternary.KiteCore
