import Ternary.HarlequinParallel

/-! A reserve changes at most one child and moves the root once. -/
namespace Ternary.Stumpbill
open Cycle Lift
set_option maxHeartbeats 6410000
set_option maxRecDepth 6416

open Palehead Maskedowl Harlequin
variable {d t h : Nat}

def reaches (P : Pack d) (x y : P.Key) := y ∈ full P x

def moves (x y : Site t) := y=x ∨ y=nextSite x

def trail (P : Pack d) (l r u v : P.Key) : Prop :=
  (reaches P l u ∧ r=v) ∨ (l=u ∧ reaches P r v)

theorem stand (P : Pack d) (x : P.Key) : reaches P x x :=
  List.mem_cons_self

theorem route {P : Pack d} {z w : Site t} {l r u v : P.Key}
    (e : reaches (node h t P) (z,l,r) (w,u,v)) :
    moves z w ∧ trail P l r u v := by
  change (w,u,v) ∈ ((z,l,r)::used P z l r) at e
  have c : trail P l r l r := Or.inl ⟨stand _ _,rfl⟩
  rcases List.mem_cons.mp e with e|e
  · obtain ⟨rfl,rfl,rfl⟩ := show w=z ∧ u=l ∧ v=r from by simpa using e
    exact ⟨Or.inl rfl,c⟩
  unfold used at e
  split at e
  · simp only [List.mem_cons,Prod.mk.injEq,List.mem_append,Greyshrike.grid_mem,List.not_mem_nil,
       or_false] at e
    rcases e with ⟨rfl,rfl,rfl⟩|⟨a,b,rfl⟩|⟨a,rfl,b⟩
    · exact ⟨Or.inr rfl,c⟩
    · exact ⟨a,Or.inl ⟨List.mem_cons_of_mem _ b,rfl⟩⟩
    · exact ⟨a,Or.inr ⟨rfl,List.mem_cons_of_mem _ b⟩⟩
  · contradiction

theorem root_unique {z w y : Site t} (m : moves z y) (n : moves w y)
    (p : z.2%2 = w.2%2) : z=w := by
  have H : z=w ∨ nextSite z=w ∨ z=nextSite w ∨ nextSite z=nextSite w := by
    unfold moves at *
    grind
  rcases H with e|e|e|e
  · exact e
  · rw [←e] at p; unfold nextSite at p; simp only at p; omega
  · rw [e] at p; unfold nextSite at p; simp only at p; omega
  · exact Palehead.injective e

end Ternary.Stumpbill
