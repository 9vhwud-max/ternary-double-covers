import Ternary.BluethroatGraph

/-! The dyadic levels below fourteen and the minimum increment for each. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

/-- Minimum occurrence increment needed for each sixteenth in
the range of the small spectrum. Twelve means beyond the table. -/
def need : Nat → Nat
  | 0 => 0
  | 4 => 4
  | 8 => 6
  | 11 => 8
  | 12 => 10
  | 13 => 10
  | 16 => 7
  | 20 => 11
  | _ => 12

theorem additive {x y : Nat} (a : x≤20) (b : y≤20) (h : need x+need y≤11) :
    x+y≤20 ∧ need (x+y)≤need x+need y := by
  have u : ∀ i j : Fin 21, need i.val+need j.val≤11 →
      i.val+j.val≤20 ∧ need (i.val+j.val)≤need i.val+need j.val := by decide +kernel
  exact u ⟨x,by omega⟩ ⟨y,by omega⟩ h

def Levels (d m t : Nat) :=
  ∃ r, r≤20 ∧ need r≤m-2 ∧ 16*t=(8*(m-2)+r)*2^d

theorem seed {d t : Nat} (a : 3≤d) (b : t+2*d=d*2^d)
    (q : 2*d≤13) : Levels d (2*d) t := by
  unfold Levels
  rcases show d=3 ∨ d=4 ∨ d=5 ∨ d=6 by omega with rfl|rfl|rfl|rfl
  · exact ⟨4,by decide,by decide,by omega⟩
  · exact ⟨8,by decide,by decide,by omega⟩
  · exact ⟨11,by decide,by decide,by omega⟩
  exact ⟨13,by decide,by decide,by omega⟩

theorem merge {j k m n t u : Nat} (a : Levels j m t) (b : Levels k n u)
    (x : 2≤m) (y : 2≤n) (l : m+n-2≤13) :
    Levels (j+k) (m+n-2) (2^k*t+2^j*u) := by
  obtain ⟨r,p,q,z⟩ := a
  obtain ⟨s,e,f,w⟩ := b
  obtain ⟨h,g⟩ := additive p e (by omega)
  refine ⟨r+s,h,by omega,?_⟩
  have d : 8*(m+n-2-2)+(r+s)=(8*(m-2)+r)+(8*(n-2)+s) := by omega
  rw [d,Nat.pow_add,Nat.mul_add,Nat.mul_left_comm 16 (2^k),
    Nat.mul_left_comm 16 (2^j),z,w]
  rw [Nat.add_mul (8*(m-2)+r) (8*(n-2)+s)]
  congr 1 <;> ac_rfl

theorem levels {d m t : Nat} (a : Tilia.Atlas d m t) (l : m≤13) :
    Levels d m t := by
  induction a with
  | point => exact ⟨0,by decide,by decide,by decide⟩
  | triangle => exact ⟨0,by decide,by decide,by decide⟩
  | affine => exact ⟨16,by decide,by decide,by decide⟩
  | normal z e => exact seed z e l
  | @idle d m t h ih =>
    obtain ⟨r,q,z,w⟩ := ih l
    refine ⟨r,q,z,?_⟩
    rw [Nat.mul_left_comm,w,Nat.pow_succ]
    ac_rfl
  | join _ _ a b ih ig =>
    have := a.min;have := b.min
    exact merge (ih (by omega)) (ig (by omega)) a.min b.min l

end Ternary.Bluethroat
