import Ternary.RosybillErase

/-! Deleting an edge toggles exactly its endpoint parities. -/
namespace Ternary.Rosybill
open Lower Chart
set_option maxHeartbeats 4070000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
noncomputable def flag (a b : Box d) : Nat := if a=b then 1 else 0

theorem Graph.erase_row (g : Graph L x F) (m : Edge L F a b) (t : Box d) :
    total L (F t)=total L (drop F a b t)+flag t a+flag t b := by
  obtain ⟨A,q⟩ := front m.1 m.2.1 (g.ne m)
  obtain ⟨u,v⟩ := g.unique m q
  rw [total_perm q,total_perm q,total_cons,total_cons,total_cons,total_cons,unchanged F u v]
  have e := g.ne m
  have r := m.2.2
  have j := (g.rev m).2.2
  by_cases i : t=a
  · subst t
    simp [drop,Is,flag,e,r];omega
  by_cases k : t=b
  · subst t
    simp [drop,Is,flag,i,j];omega
  simp [drop,Is,flag,i,k]

theorem Graph.pos (g : Graph L x F) (m : Edge L F a b) : 1≤duos L F := by
  rw [g.erase_size m]
  omega

theorem Edge.old (m : Edge L (drop F a b) s t) : Edge L F s t ∧ ¬ Is a b s t := by
  obtain ⟨i,j,k⟩ := m
  unfold drop at k
  split at k
  · contradiction
  next v => exact ⟨⟨i,j,k⟩,v⟩

theorem Edge.later (m : Edge L F s t) (u : ¬Is a b s t) :
    Edge L (drop F a b) s t :=
  ⟨m.1,m.2.1,by simp [drop,u,m.2.2]⟩

end Ternary.Rosybill
