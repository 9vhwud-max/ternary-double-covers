import Ternary.ChukarOnly

/-! Simple residual graphs on actual box values at an unmarked window. -/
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
abbrev Matrix (d : Nat) := Box d → Box d → Nat

structure Graph (L : List (Box d)) (x : Window d) (F : Matrix d) : Prop where
  cover : CometCore.Twice L
  hole : count L x=0
  sym : ∀ a b, F a b=F b a
  le : ∀ a b, F a b≤lit x a b

def Edge (L : List (Box d)) (F : Matrix d) (a b : Box d) : Prop :=
  a∈L ∧ b∈L ∧ F a b=1

def Is (a b u v : Box d) := u=a ∧ v=b ∨ u=b ∧ v=a

noncomputable def drop (F : Matrix d) (a b : Box d) : Matrix d :=
  fun u v => if Is a b u v then 0 else F u v

theorem initial (h : CometCore.Twice L) (v : count L x=0) : Graph L x (lit x) :=
  ⟨h,v,litSwap x,fun _ _ => Nat.le_refl _⟩

theorem Graph.bit (g : Graph L x F) (a b : Box d) : F a b≤1 :=
  Nat.le_trans (g.le a b) (Treetop.bit ..)

theorem Graph.mark (g : Graph L x F) (m : Edge L F a b) : Mark a b x :=
  Nat.le_antisymm (Treetop.bit ..) (m.2.2 ▸ g.le a b)

theorem Graph.rev (g : Graph L x F) (m : Edge L F a b) : Edge L F b a :=
  ⟨m.2.1,m.1,(g.sym b a).trans m.2.2⟩

theorem Graph.ne (g : Graph L x F) (m : Edge L F a b) : a≠b := by
  rintro rfl
  exact Nat.zero_ne_one ((off g.hole m.1).symm.trans (g.mark m))

theorem Graph.unique (g : Graph L x F) (m : Edge L F a b)
    (q : L.Perm (a::b::A)) : a∉A ∧ b∉A := by
  have v : live a b := Classical.byContradiction fun e =>
    Nat.zero_ne_one ((vanished e x).symm.trans (g.mark m))
  obtain ⟨t,j⟩ := v
  have u : hit a t≠0 := fun l => j (by simp [inter,l])
  have w : hit b t≠0 := fun l => j (by simp [inter,l])
  have e : total L (fun c => hit c t)≤2 := Sandgrouse.ceiling g.cover t
  rw [total_perm q,total_cons,total_cons] at e
  constructor
  · intro l
    have := member (fun c => hit c t) l
    omega
  intro l
  have := member (fun c => hit c t) l
  omega

end Ternary.Rosybill
