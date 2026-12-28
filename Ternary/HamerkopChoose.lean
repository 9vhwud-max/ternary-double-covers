import Ternary.HamerkopPlay

/-! Using a currently wide coordinate before starting a fresh team. -/
namespace Ternary.Hamerkop
open Lower Chart
set_option maxHeartbeats 2740000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake Silvereye
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

def Prepared (A M : List (Box d)) (C : List (Ticket d)) :=
  Waiting C (Solo A) ∧ ∃ G, Team A M (Solo A) G ∧ Directed C (Solo A) G

theorem rested (s : Stack C) (h : Inactive C (Solo A)) : Prepared A M C :=
  ⟨⟨s,rest_inactive h⟩, fun _ => False, fun _ _ h => h.elim, inactive_points h⟩

theorem incoming (p : Pull L U i A M) (c : Child L i A)
    (s : Prepared L U D) (u : Cut) : Prepared A M (route D i u) := by
  obtain ⟨h,G,t,a⟩ := s
  have e (j) (y : Solo A j) := solo_old c y
  refine ⟨waiting_down h e,_,team_down p e t,?_⟩
  intro P hP j hj
  obtain ⟨Q,g,_,rfl⟩ := on_route.mp hP
  exact a _ g _ (e j hj)

def Fund (L U : List (Box (d+1))) (D : List (Ticket (d+1))) (i : Fin (d+1)) :=
  ∃ F, Repairs L U i F ∧ Fee L D i F ∧ Prepared (singles L i) (singles U i)
    (F ++ route D i none)

theorem team_issue {G : Fin (d+1) → Prop} (p : FlareCut.Balanced L)
    (h : Waiting D (Solo L)) (e : Solo L i) (t : Team L U (Solo L) G)
    (a : G i) (m : BinaryAt D i → Inactive D (Solo L)) : Fund L U D i := by
  obtain ⟨F,y,r,k,g⟩ := issue_aimed p h e (t _ e a) m
  have z (j) (u : Solo (singles L i) j) := solo_old (child_free L i) u
  refine ⟨F,y,r,⟨k.1,fun _ x j u => k.2 _ x _ (z j u)⟩,
    _,team_down (pull_free L U i) z t,?_⟩
  exact fun _ x j u => g _ x _ (z j u)

theorem ready_cut (p : FlareCut.Balanced L) (v : Play L U (Solo L))
    (q : Prepared L U D) (a : ∃ i, Solo L i) : ∃ i, Fund L U D i := by
  obtain ⟨h,G,t,g⟩ := q
  by_cases z : ∃ i, Solo L i ∧ ¬BinaryAt D i
  · obtain ⟨i,e,b⟩ := z
    have hi : G i := by
      apply Classical.byContradiction; intro no
      apply b
      exact fun _ x => Nat.le_of_not_gt (fun hx => no (g _ x i e hx))
    exact ⟨_,team_issue p h e t hi (fun y => False.elim (b y))⟩
  have r : Inactive D (Solo L) := by
    intro P hP i e
    have hb : BinaryAt D i := Classical.byContradiction (fun n => z ⟨i,e,n⟩)
    exact hb _ hP
  rcases v (Solo L) (fun _ h => h) a with ⟨i,e,w⟩|⟨J,⟨i,e,hJ⟩,ht⟩
  · obtain ⟨F,y,b,k,n⟩ := issue_three p h.1 r e w
    refine ⟨i,F,y,b,rested k ?_⟩
    exact fun _ x _ u => n _ x _ (solo_old (child_free L i) u)
  exact ⟨i,team_issue p h e ht hJ (fun _ => r)⟩

end Ternary.Hamerkop
