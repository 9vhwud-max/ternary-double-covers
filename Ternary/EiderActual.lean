import Ternary.EiderEquality

namespace Ternary.Eider
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}

/-! The abstract grid is realized at any clean triple of a double cover. -/

section
/-- A letter point on a clean panel. No bound on mark multiplicity. -/
structure Cell (L : List (Box d)) (J : List (Fin d)) (v : Window d) : Prop where
  exactCover : Double L
  clean : ∀ i∈J, Clean L J v i
  letter : ∀ i∈J, ∃ a : Ink, axis v i=some a

theorem Cell.move (h : Cell L J v) (hi : i∈J) (a : Ink) : Cell L J (child v i a) := by
  refine ⟨h.exactCover,fun j hj z hz => h.clean j hj z (((same J v).update hi _).trans hz),?_⟩
  intro j hj
  by_cases eq : i=j
  · subst j; exact ⟨a,child_axis _ _ _⟩
  simpa only [child,axis_put_other _ _ _ _ eq] using h.letter j hj

theorem Cell.sublist (h : Cell L J v) {I : List (Fin d)} (hs : I⊆J) : Cell L I v :=
  ⟨h.exactCover,fun a ha w hw => h.clean a (hs ha) w (hw.restrict hs),
    fun a ha => h.letter a (hs ha)⟩

theorem Cell.common (h : Cell L J v) : Common L J v := by
  have hs : J ⊆ core L J v := fun a ha => (core_iff ..).mpr ⟨ha,h.clean a ha⟩
  exact from_panel (fun z hv b hb l hl => all_pair L J v z hv b hb l (hs hl))
    (List.Subset.refl _) (same J v)

theorem Cell.real (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : Realized (half L v i j k) := by
  have ht : [i,j,k] ⊆ J := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  refine ⟨Row,rows [i,j,k] v L,fun w => w i.val,fun w => w j.val,fun w => w k.val,?_⟩
  intro a b t
  rw [←actual h.exactCover,word_count ij ik jk (h.sublist ht).common]

def halfAt (L : List (Box d)) (v : Window d) := countAt L v / 2

def lineSum (i : Fin d) (f : Window d → Nat) (v : Window d) :=
  sum3 (fun a => f (child v i a))

def loadAt (L : List (Box d)) (v : Window d) (i : Fin d) := lineSum i (halfAt L) v

theorem twice (h : Double L) (v : Window d) : countAt L v=2*halfAt L v := by
  have := even_units h v; unfold halfAt countAt; omega

theorem Cell.edges_eq (h : Cell L J v) (hi : i∈J) :
    loadAt L v i=(edges L (put v i none) i).length := by
  let p := put v i none
  have ht : axis p i=none := axis_put_self _ _ _
  have hz := h.clean i hi p ((same J v).update hi _) ht
  have e := deg_sum _ _ (edge_pair L p i)
  have g (a : Ink) : 2*halfAt L (child v i a)=(sliceEdges (edges L p i) i a).length := by
    rw [←twice h.exactCover]
    have hp : child v i a=child p i a := by unfold p child; rw [put_twice]
    rw [hp,countAt,child_edges L p hz i ht]
  have a := g 0; have b := g 1; have c := g 2
  change sum3 (fun t => halfAt L (child v i t))=(edges L p i).length
  simp only [sum3] at e ⊢
  omega

theorem Cell.parity (h : Cell L J v) (hi : i∈J) :
    live L v i=loadAt L v i%2 := by
  obtain ⟨a,ha⟩ := h.letter i hi
  have hz := h.clean i hi _ ((same J v).update hi none) (axis_put_self _ _ _)
  rw [h.edges_eq hi]; simp [live,ha,hz]
end

/-! Tracking an opening in any of the three orientations. -/

section
open scoped Classical

/-- The k-line is empty, and both other i-letters give three light positions. -/
def Opens (L : List (Box d)) (v : Window d) (k i : Fin d) : Prop :=
  (∀ t, halfAt L (child v k t)=0) ∧
    ∀ a, some a≠axis v i → ∀ t, halfAt L (child (child v i a) k t)=1

noncomputable def door (L : List (Box d)) (v : Window d) (k i : Fin d) :=
  if Opens L v k i then 1 else 0

noncomputable def prongs (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  door L v k i * door L v k j

abbrev Chart3 (d : Nat) := Ink → Ink → Ink → Window d

structure Marking (V : Chart3 d) (i j k : Fin d) : Prop where
  read : ∀ a b c, axis (V a b c) i=some a ∧ axis (V a b c) j=some b ∧ axis (V a b c) k=some c
  first : ∀ a b c t, child (V a b c) i t=V t b c
  second : ∀ a b c t, child (V a b c) j t=V a t c
  third : ∀ a b c t, child (V a b c) k t=V a b t

def shift (V : Chart3 d) : Chart3 d := fun a b c => V c a b

def marks (L : List (Box d)) (V : Chart3 d) : Map3 :=
  fun a b c => halfAt L (V a b c)

variable {V : Chart3 d}

theorem marking_tile (v : Window d) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Marking (tile v i j k) i j k :=
  ⟨read_tile ij ik jk v,fun _ _ _ => tile_i,fun _ _ _ => tile_j ij,fun _ _ _ => tile_k ik jk⟩

theorem Marking.rotate (h : Marking V i j k) : Marking (shift V) j k i :=
  ⟨fun a b c => ⟨(h.read c a b).2.1,(h.read c a b).2.2,(h.read c a b).1⟩,
   fun a b c => h.second c a b,fun a b c => h.third c a b,fun a b c => h.first c a b⟩

theorem Marking.matching (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    Opens L (V a b c) k i ∧ Opens L (V a b c) k j ↔ Fork (marks L V) a b := by
  unfold Opens
  simp only [h.first,h.second,h.third,(h.read a b c).1,(h.read a b c).2.1,
    ne_eq,Option.some.injEq]
  constructor
  · rintro ⟨⟨hz,hi⟩,_,hj⟩ t
    exact ⟨hz t,fun y hy => hj y hy t,fun x hx => hi x hx t⟩
  exact fun e => ⟨⟨fun t => (e t).zero,fun x hx t => (e t).col _ hx⟩,
    fun t => (e t).zero,fun y hy t => (e t).row _ hy⟩

theorem Marking.value (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    prongs L (V a b c) i j k=flag (marks L V) a b := by
  have e := h.matching L a b c
  unfold prongs door flag
  split <;> split <;> split <;> first | decide | grind

theorem Marking.directions (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => prongs L (V a b c) i j k)=3*countForks (marks L V) := by
  have e : (fun a b c => prongs L (V a b c) i j k) =
      (fun a b (_ : Ink) => flag (marks L V) a b) :=
    funext fun a => funext fun b => funext fun c => h.value L a b c
  rw [e]
  change sum3 (fun _ => countForks (marks L V)) = _
  simp only [sum3]; omega
end

/-! A sharp simultaneous opening price on every clean triple. -/

section
noncomputable def forksAt (L : List (Box d)) (i j k : Fin d) (v : Window d) :=
  prongs L v i j k + prongs L v j k i + prongs L v k i j

def off (L : List (Box d)) (v : Window d) (i : Fin d) := 1-live L v i

def tollAt (L : List (Box d)) (i j k : Fin d) (v : Window d) :=
  storm L v * weight3 (off L v j) (off L v i) (off L v k)

theorem volume_add (F G : Map3) :
    volume3 (fun a b c => F a b c+G a b c)=volume3 F+volume3 G := by
  simp only [volume3,pageZ,area,horiz,sum3]; omega

theorem Marking.cyclic {V : Chart3 d} (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => forksAt L i j k (V a b c))=3*totalForks (marks L V) := by
  have e (f : Weight d) : volume3 (fun a b c => f (V a b c))=
      volume3 (fun a b c => f (shift V a b c)) :=
    (volume_rotate (fun a b c => f (V a b c))).symm
  have f (p : Weight d) : volume3 (fun a b c => p (shift V a b c))=
      volume3 (fun a b c => p (shift (shift V) a b c)) :=
    (volume_rotate (fun a b c => p (shift V a b c))).symm
  unfold forksAt totalForks
  rw [volume_add,volume_add,h.directions,e (fun w => prongs L w j k i),h.rotate.directions,
    e (fun w => prongs L w k i j),f (fun w => prongs L w k i j),h.rotate.rotate.directions,
    Nat.mul_add,Nat.mul_add]
  rfl

theorem Marking.expense {V : Chart3 d} (h : Marking V i j k) (hi : i∈J) (hj : j∈J)
    (hk : k∈J) (a b c : Ink) (p : Cell L J (V a b c)) :
    tollAt L i j k (V a b c)=cost (marks L V) a b c := by
  have t : storm L (V a b c)=big (halfAt L (V a b c)) := by
    have e := twice p.exactCover (V a b c)
    unfold storm big; split <;> split <;> omega
  unfold tollAt cost off idle
  rw [t,p.parity hi,p.parity hj,p.parity hk]
  simp only [loadAt,lineSum,h.first,h.second,h.third,horiz,vert,pageZ,marks]
  rfl

def sumOn (i j k : Fin d) (f : Weight d) (v : Window d) :=
  volume3 (fun a b c => f (tile v i j k a b c))

/-- The fork price for the actual marks of a double cover, without any cap. -/
theorem sharp_price (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    4*sumOn i j k (forksAt L i j k) v ≤ 3*sumOn i j k (tollAt L i j k) v := by
  have m := marking_tile v ij ik jk
  have e : sumOn i j k (tollAt L i j k) v = toll (marks L (tile v i j k)) := by
    apply congrArg volume3
    funext a b c
    exact m.expense hi hj hk a b c (((h.move hk c).move hj b).move hi a)
  rw [e,sumOn,m.cyclic,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 3 (three_price (h.real hi hj hk ij ik jk))
end

end Ternary.Eider
