import Ternary.HaloAxis

/-! Local replacements can be used on disjoint lists, or on results
of previous replacements. No disjointness of their supports is needed. -/
namespace Ternary.JadeSlice
open Lower Chart DawnMix
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {A M B N C L : List (Box d)} {r s : Nat}

structure Replace (A M B N : List (Box d)) (r : Nat) : Prop where
  profile : ∀ t, tally A t+2*tally M t=tally B t+2*tally N t
  count : B.length+N.length+r=A.length+M.length

def Saves (A M : List (Box d)) (r : Nat) := ∃ B N, Replace A M B N r

theorem Replace.comp (a : Replace A M B N r) (b : Replace B N C L s) :
    Replace A M C L (r+s) :=
  ⟨fun t => (a.profile t).trans (b.profile t), by have := a.count;have := b.count;omega⟩

theorem Replace.join (a : Replace A M B N r) {X Y : List (Box d)}
    (b : Replace C L X Y s) :
    Replace (A++C) (M++L) (B++X) (N++Y) (r+s) := by
  constructor
  · intro t
    simp only [Cycle.count_join]
    have := a.profile t; have := b.profile t; omega
  simp only [List.length_append];have := a.count;have := b.count;omega

theorem unchanged (A M : List (Box d)) : Replace A M A M 0 :=
  ⟨fun _ => rfl, rfl⟩

private theorem cnt {A B : List (Box d)} (p : A.Perm B) (t : Point d) :
    tally A t = tally B t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [tally,List.map_cons,List.sum_cons] at *;omega
  | swap => simp only [tally,List.map_cons,List.sum_cons];omega
  | trans _ _ a b => exact a.trans b

theorem reorder (a : A.Perm B) (b : M.Perm N) : Replace A M B N 0 :=
  ⟨fun t => by rw [cnt a,cnt b],by rw [a.length_eq,b.length_eq,Nat.add_zero]⟩

theorem collapse (b : Box d) : Replace [b,b] [] [] [b] 1 := by
  refine ⟨?_,rfl⟩
  intro t;simp [tally];omega

theorem twins {b c e : Box d} (p : ∀ t, hit b t + hit c t = hit e t) :
    Replace [b,c] [] [e] [] 1 ∧ Replace [] [b,c] [] [e] 1 := by
  constructor <;> refine ⟨?_,rfl⟩ <;> intro t <;> simp [tally,p]

theorem singleton (b : Box d) (i : Fin (d+1)) (x y z : Fin 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (t : Point (d+1)) :
    hit (extendAt b i (.one x)) t+hit (extendAt b i (.one y)) t =
    hit (extendAt b i (.omitOne z)) t := by
  have side (u : Fin 3) :
      (Side.one x).hit u + (Side.one y).hit u = (Side.omitOne z).hit u := by
    clear t i b;revert x y z u;decide
  induction d with
  | zero =>
    rw [show i=0 by omega];simp [hit,extendAt,side]
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      change (Side.one x).hit t.1 * hit b t.2 + (Side.one y).hit t.1 * hit b t.2 =
        (Side.omitOne z).hit t.1 * hit b t.2
      rw [←Nat.add_mul,side]
    | succ j =>
      change b.1.hit t.1 * hit (extendAt b.2 j (.one x)) t.2 +
        b.1.hit t.1 * hit (extendAt b.2 j (.one y)) t.2 = _
      rw [←Nat.mul_add,ih b.2 j t.2]
      rfl

theorem mergeAny (b : Box d) (i : Fin (d+1)) (x y z : Fin 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let u := extendAt b i (.one x)
    let v := extendAt b i (.one y)
    let w := extendAt b i (.omitOne z)
    Replace [u,v] [] [w] [] 1 ∧ Replace [] [u,v] [] [w] 1 :=
  twins (singleton b i x y z xy xz yz)

theorem Saves.fee (a : Saves A M r) (h : Mixed A M) (lo : Floor d) :
    2^d+r ≤ A.length+M.length := by
  obtain ⟨B,N,g⟩ := a
  have b : Mixed B N := by intro t;rw [←g.profile t];exact h t
  have := lo _ _ b; have := g.count;omega

theorem Saves.join (a : Saves A M r) (b : Saves B N s) :
    Saves (A++B) (M++N) (r+s) := by
  obtain ⟨_,_,u⟩ := a
  obtain ⟨_,_,v⟩ := b
  exact ⟨_,_,u.join v⟩

inductive Face (A M : List (Box d)) : (k : Nat) → List (Box k) → List (Box k) → Prop where
  | start : Face A M d A M
  | fix {k : Nat} {B N : List (Box (k+1))} (f : Face A M (k+1) B N)
      (i : Fin (k+1)) (v : Fin 3) :
      Face A M k (restrictList B i v) (restrictList N i v)

theorem faceFee {k : Nat} {B N : List (Box k)} (h : Mixed A M)
    (f : Face A M k B N) (lo : Floor k) (a : Saves B N r) :
    2^k+r ≤ B.length+N.length := by
  apply a.fee _ lo
  clear a lo
  induction f with
  | start => exact h
  | fix _ i v ih => exact HaloAxis.sliceMixed ih i v

end Ternary.JadeSlice
