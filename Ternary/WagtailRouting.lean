import Ternary.WagtailPlane

/-! A common directed routing and the unavoidable unreciprocated incidence at odd order. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

def Routing (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) :=
  ∀ i, i ≠ s → Aim L s i (f i)

theorem routing (H : Hub L s o) : ∃ f, Routing L s f := by
  have p (i : Fin d) : ∃ j, i ≠ s → Aim L s i j := by
    by_cases t : i=s
    · exact ⟨s,fun e => (e t).elim⟩
    obtain ⟨j,a⟩ := choose_aim H i t; exact ⟨j,fun _ => a⟩
  exact ⟨fun i => Classical.choose (p i),fun i => Classical.choose_spec (p i)⟩

def pick (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  if i=s then 0 else if j=f i then 1 else 0

def votes (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) := pick s f i j + pick s f j i

theorem vote_rev (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    votes s f i j = votes s f j i := Nat.add_comm _ _

theorem pick_one (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    pick s f i j ≤ 1 := by unfold pick; grind

theorem pick_total (s : Fin d) (f : Fin d → Fin d) : plane (pick s f) = d-1 := by
  have p (i : Fin d) : sumI (pick s f i)+base s i = 1 := by
    by_cases t : i=s
    · unfold pick; simp [t,base,sumI_zero]
    · unfold pick; simp [t,base,sumI_delta]
  have t := congrArg sumI (funext p)
  rw [sumI_add,base_sum,one_count] at t
  unfold plane; omega

theorem vote_total (s : Fin d) (f : Fin d → Fin d) : plane (votes s f) = 2*(d-1) := by
  have r : plane (fun i j => pick s f j i) = plane (pick s f) :=
    (Sora.transpose (pick s f)).symm
  unfold votes
  rw [plane_sum,r,pick_total]; omega

theorem Routing.aim (F : Routing L s f) (q : pick s f i j = 1) : Aim L s i j := by
  unfold pick at q; split at q
  · contradiction
  · next a =>
    split at q
    · next e => subst j; exact F i a
    · contradiction

theorem Routing.diag (F : Routing L s f) (i : Fin d) : pick s f i i = 0 := by
  by_cases e : pick s f i i = 1
  · exact ((F.aim e).ne rfl).elim
  have := pick_one s f i i; omega

theorem vote_price (H : Hub L s o) (F : Routing L s f) (i j : Fin d) :
    votes s f i j ≤ 2 ∧ (0 < votes s f i j → 3 ≤ Xij L i j) ∧ 2*votes s f i j ≤ Xij L i j := by
  have := pick_one s f i j; have := pick_one s f j i
  unfold votes
  by_cases a : pick s f i j = 1
  · have t := (F.aim a).heavy
    by_cases b : pick s f j i = 1
    · have := (F.aim a).mutual (F.aim b) H; omega
    omega
  by_cases b : pick s f j i = 1
  · have t := (F.aim b).heavy
    rw [Xij_symm L j] at t; omega
  omega

theorem odd_route (ev : (d-1)%2=1) (F : Routing L s f) :
    ∃ i j, pick s f i j=1 ∧ pick s f j i=0 := by
  apply Classical.byContradiction; intro h
  have r (i j) : pick s f i j = pick s f j i := by
    have p : ¬(pick s f i j=1 ∧ pick s f j i=0) := fun e => h ⟨i,j,e⟩
    have q : ¬(pick s f j i=1 ∧ pick s f i j=0) := fun e => h ⟨j,i,e⟩
    have := pick_one s f i j; have := pick_one s f j i; omega
  have e : plane (pick s f)%2 = 0 := even_degree (pick s f) r F.diag
  rw [pick_total] at e
  omega

end Ternary.Wagtail
