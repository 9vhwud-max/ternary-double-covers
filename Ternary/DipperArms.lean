import Ternary.DipperPeak

/-! The unique excess edge is the sole spoke; all four remaining axes pair off. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Wagtail

variable {f : Fin 6 → Fin 6}

theorem Peak.split (H : Peak A s o) (hp : 0<spoke A s) (F : Routing A s f) :
    ∃ r, r≠s ∧ Xij A r s=3 ∧
    ∀ i, i≠s → i≠r → ∀ j, Xij A i j=2*votes s f i j := by
  obtain ⟨r,j,rj,t,v,_⟩ := odd_edge H.toHub F (by decide) (by rw [H.c])
  let R := residue A s f
  have total : plane R=2 := by
    have a := residue_total H.toHub F
    rw [H.c] at a; unfold R; omega
  have u : R r j=1 := by simp [R,residue,t,v]
  have l : 1≤sumI (R r) := by have := sumI_ge (R r) j; omega
  have z : R j r=1 := (residue_rev A s f j r).trans u
  have m : 1≤sumI (R j) := by have := sumI_ge (R j) r; omega
  have outside (i : Fin 6) (ir : i≠r) (ij : i≠j) (k : Fin 6) :
      Xij A i k=2*votes s f i k := by
    have a : sumI (R i)+sumI (R r)+sumI (R j)≤plane R :=
      sum_three_le (fun w => sumI (R w)) ir ij rj
    have b := sumI_ge (R i) k
    have w : R i k=0 := by omega
    have := (vote_price H.toHub F i k).2.2
    unfold R residue at w; omega
  have c : s=r ∨ s=j := by
    by_cases sr : s=r
    · exact .inl sr
    right; apply Classical.byContradiction; intro sj
    have h (i) : Xij A s i=0 := by
      have e := outside s sr sj i
      have p := (vote_price H.toHub F s i).2.1
      have t : votes s f s i≤1 := by
        have v : pick s f s i=0 := by simp [pick]
        unfold votes; rw [v,Nat.zero_add]; unfold pick; split <;> grind
      by_cases g : 0<votes s f s i
      · have := p g; omega
      omega
    have d := hp
    rw [spoke,funext h,sumI_zero] at d; omega
  rcases c with c|c
  · subst r
    exact ⟨j,rj.symm,(Xij_symm A j s).trans t,outside⟩
  · subst j
    exact ⟨r,rj,t,fun i a b => outside i b a⟩

structure Arms (A : List (Box 6)) (s r : Fin 6) (o : Fin 6 → Z) : Prop extends Peak A s o where
  rs : r≠s
  stem : Xij A r s=3
  pair : ∀ i, i≠r → i≠s →
    ∃ j, i≠j ∧ j≠r ∧ j≠s ∧ Xij A i j=4 ∧ ∀ k, k≠j → Xij A i k=0

theorem Peak.arms (H : Peak A s o) (hp : 0<spoke A s) : ∃ r, Arms A s r o := by
  obtain ⟨f,F⟩ := routing H.toHub
  obtain ⟨r,rs,stem,h⟩ := H.split hp F
  have bit (i j) : pick s f i j≤1 := by unfold pick; split <;> grind
  have back (i j) (ir : i≠r) (is' : i≠s) (p : 0<Xij A i j) :
      Xij A i j=4 ∧ j=f i ∧ j≠s ∧ i=f j := by
    have e := h i is' ir j
    have g := vote_price H.toHub F i j
    have q := g.2.1 (by omega)
    have u := bit i j; have w := bit j i
    unfold votes at e
    have x : pick s f i j=1 := by omega
    have y : pick s f j i=1 := by omega
    exact ⟨by omega,by unfold pick at x; split at x <;> grind,
      by unfold pick at y; split at y <;> grind,
      by unfold pick at y; split at y <;> grind⟩
  have f₀ : f r=s := by
    by_cases z : f r=s
    · exact z
    have p := residue_total H.toHub F
    rw [H.c] at p
    have t := sumI_ge (residue A s f r) s
    have y := sumI_ge (residue A s f s) r
    have q := two_rows (residue A s f) rs
    rw [residue_rev A s f s r] at y
    have b : residue A s f r s=3 := by simp [residue,stem,votes,pick,rs,Ne.symm z]
    omega
  refine ⟨r,H,rs,stem,?_⟩
  intro i ir is'
  have e := F i is'
  obtain ⟨z,_,p,u⟩ := back i (f i) ir is' (by have := e.heavy; omega)
  have t : f i≠r := by intro h; rw [h,f₀] at u; exact is' u
  refine ⟨f i,e.ne,t,p,z,?_⟩
  intro k g
  by_cases w : 0<Xij A i k
  · exact (g (back i k ir is' w).2.1).elim
  omega

end Ternary.Dipper
