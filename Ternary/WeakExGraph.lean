import Ternary.WeakExLift
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

open Lift

theorem cold (h : hot x = 0) (i : Fin 4) : flag i x = 0 := by
  have z : flag i x ≤ deg x := sumI_ge (fun a => flag a x) i
  unfold hot at h; split at h <;> omega

theorem nodown (cov : Double L) (t : Fin d) (i : Fin 4) :
    ¬ changes (build 4 L) (tl t) (hd i) := by
  rintro ⟨z,v,_,u⟩
  obtain ⟨x,y,rfl⟩ := split_win z
  rw [tl_put,front_field cov,front_field cov] at u; contradiction

theorem within (a b : Fin d) : changes (build 4 L) (tl a) (tl b) ↔ changes L a b := by
  constructor
  · rintro ⟨z,v,h,u⟩
    obtain ⟨x,y,rfl⟩ := split_win z
    rw [back_field] at h
    rw [tl_put,back_field,back_field] at u
    by_cases e : copies x % 2 = 0
    · rw [e,Nat.zero_mul] at h;contradiction
    have q : copies x %2 = 1 := by omega
    rw [q,Nat.one_mul] at h
    rw [q,Nat.one_mul,Nat.one_mul] at u
    exact ⟨y,v,h,u⟩
  · rintro ⟨y,v,h,u⟩
    let x : Window 4 := (some 2,some 2,some 2,some 2,())
    have e : copies x % 2 = 1 := by decide +kernel
    exact ⟨pre x y,v,by rw [back_field,e,Nat.one_mul,h],
      by rw [tl_put,back_field,back_field,e,Nat.one_mul,Nat.one_mul];exact u⟩

theorem stays (cov : Double L) (t : Fin d) {a : Fin (d+4)}
    (p : Path (build 4 L) (tl t) a) : ∃ k, a = tl k ∧ Path L t k := by
  induction p with
  | nil => exact ⟨t,rfl,.nil _⟩
  | @step u v _ f ih =>
    obtain ⟨k,rfl,h⟩ := ih
    rcases split v with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact False.elim (nodown cov k j f)
    exact ⟨j,rfl,.step h ((within k j).mp f)⟩

private theorem disjoint (cov : Double L) (t : Fin d) (j : Fin 4) :
    ¬ Path (build 4 L) (tl t) (hd j) := by
  intro a
  obtain ⟨k,g,_⟩ := stays cov t a
  have := congrArg Fin.val g;simp [hd,tl] at this;omega

def Four (L : List (Box d)) := ∀ i, sumI (component L i) ≤ 4

theorem four_step (cov : Double L) (w : Four L) : Four (build 4 L) := by
  have small (a b : Fin d) (p : Path (build 4 L) (tl a) (tl b)) : Path L a b := by
    obtain ⟨k,e,h⟩ := stays cov a p
    simp [tl] at e;rw [e];exact h
  intro i;rw [split_sum]
  rcases split i with ⟨j,rfl⟩|⟨j,rfl⟩
  · have z (t : Fin d) : component (build 4 L) (hd j) (tl t) = 0 :=
      ite_eq_right (fun r => disjoint cov t j r.2)
    rw [funext z,sumI_zero,Nat.add_zero]
    have q (k) : component (build 4 L) (hd j) (hd k) ≤ 1 := by
      unfold component;split <;> decide
    exact Nat.le_trans (sumI_mono q) (by decide)
  · have z (k : Fin 4) : component (build 4 L) (tl j) (hd k) = 0 :=
      ite_eq_right (fun r => disjoint cov j k r.1)
    rw [funext z,sumI_zero,Nat.zero_add]
    apply Nat.le_trans _ (w j)
    apply sumI_mono; intro t
    unfold component;split
    · rename_i c
      rw [ite_eq_left ⟨small _ _ c.1,small _ _ c.2⟩];decide
    exact Nat.zero_le _

def Aligned (L : List (Box d)) :=
  ∀ z i j, field L i z %2 = 1 → field L j z %2 = 1 → i=j ∨ changes L i j

theorem aligned_step (cov : Double L) (g : Aligned L) : Aligned (build 4 L) := by
  rintro z i j q r
  obtain ⟨x,y,rfl⟩ := split_win z
  rcases split i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases split j with ⟨b,rfl⟩|⟨b,rfl⟩
  · by_cases t : a=b
    · exact .inl (by rw [t])
    obtain ⟨u,v⟩ := cross _ _ t
    exact .inr ⟨pre (center a b) y,none,by rw [front_field cov,u],
      by rw [hd_put,front_field cov,front_field cov];exact v⟩
  · rw [front_field cov] at q
    rw [back_field,(rays _ _ q).2.1] at r;omega
  · rw [front_field cov] at r
    rw [back_field,(rays _ _ r).2.1] at q;omega
  · rw [back_field] at q r
    by_cases e : copies x % 2 = 0
    · rw [e,Nat.zero_mul] at q;contradiction
    have p : copies x %2=1 := by omega
    rw [p,Nat.one_mul] at q r
    rcases g _ _ _ q r with h|h
    · exact .inl (by rw [h])
    exact .inr ((within a b).mpr h)

theorem serves_iff (a : Aligned L) (i : Fin d) (z : Window d) :
    serves L i z ↔ field L i z %2 = 1 ∧ ∃ u, count L (put z i u) = 0 := by
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨t,h⟩
  refine ⟨⟨t,fun j q => ?_⟩,h⟩
  rcases a z i j t q with p|p
  · rw [p];exact Nat.le_refl _
  exact ordered _ _ p

end Ternary.Active.Refine.Foot.Offset.WeakEx
