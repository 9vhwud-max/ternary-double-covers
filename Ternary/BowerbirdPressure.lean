import Ternary.BowerbirdFive

/-! Two demands on disjoint subfamilies, plus the chosen panel itself. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

variable {U : List (List (Box 5))} {D E : List (Box 5)}
  {i j k : Fin 5} {w : Nat}

theorem misses (h : Regular U) (p : Dense U i w) (m : D∈U) (f : Fan D i) :
    ∃ r s, r≠i ∧ s≠i ∧ ¬broad D i r ∧ ¬broad D i s ∧
      ∀ C∈U, Fan C i → ¬(broad C i r ∧ broad C i s) := by
  obtain ⟨j,k,r,s,a,b,ri,si,_,u⟩ := endpoints f
  have block (C) (l : C∈U) (g : Fan C i)
      (x : broad D i r ∨ broad C i r) (y : broad D i s ∨ broad C i s) : False := by
    apply no_union h p m l f g
    intro t
    rcases u t with e|rfl|rfl|rfl|rfl
    · exact .inl e
    · exact .inr (.inl a)
    · exact .inr (.inl b)
    · exact .inr x
    exact .inr y
  obtain ⟨X,mx,fx,rx⟩ := find_ray p ri
  obtain ⟨Y,my,fy,sy⟩ := find_ray p si
  exact ⟨r,s,ri,si,fun q => block Y my fy (.inl q) (.inr sy),
    fun q => block X mx fx (.inr rx) (.inl q),
    fun C l g t => block C l g (.inr t.1) (.inr t.2)⟩

theorem fan_load (h : Regular U) (p : Dense U i w) : 2*w+1≤countAt U i := by
  obtain ⟨j,l⟩ : ∃ j : Fin 5, j≠i := by
    by_cases a : i=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm a⟩
  obtain ⟨D,m,f,_⟩ := find_ray p l
  obtain ⟨r,s,u,v,a,b,q⟩ := misses h p m f
  let z := fun C => if C=D then 1 else 0
  have k := top z m
  have g : z D=1 := ite_eq_left rfl
  have o (C) (n : C∈U) : ray C i r+ray C i s+z C≤active C i := by
    by_cases e : C=D
    · subst C;simp [ray,active,g,f,a,b]
    have t := q C n
    unfold ray active z
    grind
  have y := total_le _ _ _ o
  rw [total_plus,total_plus] at y
  have w1 := p.2 _ u
  have w2 := p.2 _ v
  unfold countAt
  unfold reach at w1 w2
  omega

end Ternary.Bowerbird
