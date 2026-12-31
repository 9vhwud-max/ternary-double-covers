import Ternary.StarjayRecover

/-! A canonical cover in native boxes is a unique reduced book. -/
namespace Ternary.Greywing
open Cycle Lift
set_option maxHeartbeats 6890000
set_option maxRecDepth 6896

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}
open Starjay

def CanonicalList (A : List (Box d)) := ∀ b∈A, Canonical (unpack b)

def Displays (A : List (Box d)) (k : Nat) (B : Hue → Nat) (ws : Weights) :=
  ws.length=d ∧ normed ws ∧ weight B ws=k ∧ (rows A).Perm (rows (book B ws))

theorem read {A : List (Box d)} {B : Hue → Nat} {ws : Weights}
    (t : 1≤d) (h : Displays A k B ws) :
    Represents d k (lookup (rows A)) B ws := by
  obtain ⟨e,n,m,p⟩ := h
  subst d
  refine ⟨rfl,n,m,?_⟩
  intro a x l
  exact (p.count_eq (paint a x)).trans (read_book B ws t a x l)

theorem normal {A : List (Box d)} (t : 1≤d) (c : CanonicalList A)
    (h : ∀ x, tally A x=k) :
    ∃ B ws, Displays A k B ws ∧ ∀ C vs, Displays A k C vs → B=C ∧ ws=vs := by
  have u : ∀ b∈rows A, b.length=d ∧ Canonical b := by
    intro b l
    obtain ⟨w,e,rfl⟩ := List.mem_map.mp l
    exact ⟨length w,c w e⟩
  have z : ∀ x : Pt, x.length=d → sumAt (rows A) x = k := by
    intro x e
    obtain ⟨w,rfl⟩ := decode x e
    unfold sumAt rows
    simp only [List.map_map,Function.comp_def,point]
    exact h w
  obtain ⟨B,ws,p,q⟩ := canonical_table t (fun b v => (u b v).2) z
  exact ⟨B,ws,⟨p.1,p.2.1,p.2.2.1,recover t u p⟩,fun C vs r => q C vs (read t r)⟩

theorem measure {A : List (Box d)} {B : Hue → Nat} {ws : Weights}
    (h : Displays A k B ws) :
    2*A.length=2^d*(2*tri B+3*plus ws+3*minus ws) := by
  have e := h.2.2.2.length_eq
  rw [count_rows,count_rows] at e
  rw [e,book_size,h.1]

end Ternary.Greywing
