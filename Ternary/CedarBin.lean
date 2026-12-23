import Ternary.CedarPivot

/-! Separate the 22-rows by an additive code for their first two layers. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option synthInstance.maxSize 512

abbrev Low := Nat × Nat × Nat × Nat × Nat

def low4 (x : P4) : Low := (x.1.1.1.1,x.1.1.1.2,x.1.1.2.1,x.1.2.1.1,x.2.1.1.1)

def stamp : Low → Nat
  | (a,b,c,d,e) => a+32*b+1024*c+32768*d+1048576*e

def tag (x : P4) := stamp (low4 x)

def fitsLow (p q : Low) := decide (p.1 ≤ q.1) && decide (p.2.1 ≤ q.2.1) &&
  decide (p.2.2.1 ≤ q.2.2.1) && decide (p.2.2.2.1 ≤ q.2.2.2.1) &&
  decide (p.2.2.2.2 ≤ q.2.2.2.2)

def keys : List Low := (Aster.tables.map low4).eraseDups

def items (k : Nat) := (Aster.tables.filter fun x => tag x == k).eraseDups

theorem tag_add (x y : P4) : tag (add4 x y) = tag x + tag y := by
  simp only [tag,stamp,low4,add4,add,shape]
  omega

theorem key_ok {x} (h : x ∈ Aster.tables) : low4 x ∈ keys :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem items_ok {x} (h : x ∈ Aster.tables) : x ∈ items (tag x) :=
  List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨h,beq_self_eq_true _⟩)

theorem fits_low {x y} (u : fits4 x y = true) : fitsLow (low4 x) (low4 y) = true := by
  simp only [fits4,Xylem.fits,Bool.and_eq_true] at u
  simp only [fitsLow,low4,Bool.and_eq_true]
  grind

def choices (v : P4) := keys.filter (fun k => fitsLow k (low4 v))

theorem choices_ok {x v} (h : x ∈ Aster.tables) (g : fits4 x v = true) :
    low4 x ∈ choices v := List.mem_filter.mpr ⟨key_ok h,fits_low g⟩

def pool (v : P4) :=
  ((choices v).flatMap (fun k => items (stamp k))).filter (fun x => fits4 x v)

theorem pool_ok {x v} (h : x ∈ Aster.tables) (g : fits4 x v = true) :
    x ∈ pool v :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨low4 x,choices_ok h g,items_ok h⟩,g⟩

def checkThird (z : P4) :=
  decide (46 ≤ 7*c40 z + 6*c41 z + 4*c42 z) &&
    (if mass4 z = 22 then (items (tag z)).contains z else Xylem.units z && scan z)

def pairTest (u v : P4) :=
  let a := pool v
  a.any fun x => a.any fun y =>
    let p := add4 x y
    fits4 p u && (let z := minus4 u p; fits4 z v && checkThird z)

def possible (x : Grid) :=
  let u := massRow x.1 x.2
  decide (68 ≤ mass4 u) || pairTest u (add4 x.1 x.2)

theorem check_ok {z} (h : Screen z) : checkThird z = true := by
  simp only [checkThird,h.fare,decide_true,Bool.true_and]
  split
  · next e => exact List.contains_iff_mem.mpr (items_ok (h.near e))
  · rw [h.first,h.good]; rfl

theorem possible_ok {a b} (u : Present a b) : possible (a,b) = true := by
  simp only [possible,Bool.or_eq_true,decide_eq_true_eq]
  by_cases m : 68 ≤ mass4 (massRow a b)
  · exact .inl m
  obtain ⟨x,p,y,q,z,w⟩ := u.small (by omega)
  refine .inr (List.any_eq_true.mpr ⟨x,pool_ok p w.px,List.any_eq_true.mpr
    ⟨y,pool_ok q w.py,?_⟩⟩)
  simp only [w.total,fits4_plus,cancel4,w.pz,check_ok w.r,Bool.true_and]

end Ternary.Cedar
