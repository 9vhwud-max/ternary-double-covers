import Ternary.FlareTurn
import Ternary.FlarePick

/-! Simulate the even part of arbitrary ordinary traces by masks.
On each sheet each occurrence sends its quotient to its original
prefix, but its low bit is pooled before division at a prefix point. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 1800000
abbrev Atom := Side × Side × Side × Nat
def a (b : Atom) := b.1
def b (s : Atom) := s.2.1
def c (s : Atom) := s.2.2.1
def wt (s : Atom) := s.2.2.2
def field (Q : List Atom) := arr Q a b c wt
def num (Q : List Atom) := left Q a b c wt
def bill (Q : List Atom) := tax Q a b c wt
def points (f : Array3) : List Atom :=
  [0,1,2].flatMap fun i : I => [0,1,2].flatMap fun j : I =>
    [0,1,2].map fun k : I => (.one i,.one j,.one k,f i j k)

private theorem pick (f : I → Nat) (i : I) :
    tri (fun j => (Side.one j).hit i * f j) = f i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;>
    simp [tri,Side.hit]

theorem pointSum (f : Array3) (g : Atom → Nat) :
    total (points f) g = cube (fun i j k => g (.one i,.one j,.one k,f i j k)) := by
  simp only [total,points,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.map_append,List.sum_append,List.sum_cons,List.sum_nil,cube,tri]
  omega

theorem exact (f : Array3) : field (points f) = f := by
  funext i j k
  rw [field,arr,pointSum]
  have e (r s : I) :
      tri (fun t => (Side.one r).hit i * (Side.one s).hit j * (Side.one t).hit k * f r s t) =
        (Side.one r).hit i * ((Side.one s).hit j * f r s k) := by
    simp only [tri,Nat.mul_assoc,←Nat.mul_add]
    have h := pick (f r s) k
    simp only [tri] at h;rw [h]
  change tri (fun r => tri (fun s => tri (fun t =>
    (Side.one r).hit i * (Side.one s).hit j * (Side.one t).hit k * f r s t))) = _
  have t (r : I) : tri (fun s => (Side.one r).hit i * ((Side.one s).hit j * f r s k)) =
      (Side.one r).hit i * f r j k := by
    have h := pick (fun s => f r s k) j
    simp only [tri,←Nat.mul_add] at *
    rw [h]
  simp only [e,t]
  exact pick (fun r => f r j k) i

theorem pointBill (f : Array3) : num (points f) ≤ cube f ∧ bill (points f) = 3*num (points f) := by
  have y (i : I) : size (.one i) = 1 := by revert i;decide
  simp only [num,left,bill,tax,pointSum,a,b,c,wt,cheap,singles,y]
  constructor
  · apply monotone;intro i j k;simp;omega
  · simp only [cube,tri];simp;omega

theorem join (P Q : List Atom) :
    field (P++Q) = (fun i j k => field P i j k + field Q i j k) ∧
    num (P++Q) = num P + num Q ∧ bill (P++Q) = bill P + bill Q := by
  refine ⟨?_,?_,?_⟩
  · funext i j k;simp only [field,arr,total,List.map_append,List.sum_append]
  · simp only [num,left,total,List.map_append,List.sum_append]
  · simp only [bill,tax,total,List.map_append,List.sum_append]

variable {d : Nat}
def pack (L : List (Box (d+3))) (f : Box (d+3) → Nat) : List Atom :=
  L.map fun r => (first r,second r,third r,f r)

theorem transport (L : List (Box (d+3))) (f : Box (d+3) → Nat) :
    field (pack L f) = arr L first second third f ∧
    num (pack L f) = left L first second third f ∧
    bill (pack L f) = tax L first second third f := by
  refine ⟨?_,?_,?_⟩
  · funext i j k;simp only [pack,field,arr,total,List.map_map,Function.comp_def,a,b,c,wt]
  · simp only [pack,num,left,total,List.map_map,Function.comp_def,a,b,c,wt]
  · simp only [pack,bill,tax,total,List.map_map,Function.comp_def,a,b,c,wt]

theorem broad {A : List (Box (d+3))} (f : Box (d+3) → Nat) (p : Pairs A) :
    wide (pack A f) a ∧ wide (pack A f) b ∧ wide (pack A f) c ∧
    marked (pack A f) wt = marked A f := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r t;obtain ⟨s,e,rfl⟩ := List.mem_map.mp t;exact (p s e).1
  · intro r t;obtain ⟨s,e,rfl⟩ := List.mem_map.mp t;exact (p s e).2.1
  · intro r t;obtain ⟨s,e,rfl⟩ := List.mem_map.mp t;exact (p s e).2.2
  simp only [pack,marked,total,List.map_map,Function.comp_def,wt]

end Ternary.FlareAtom
