import Ternary.DawnFindFour
namespace Ternary.DawnFind
open Beacon
set_option maxHeartbeats 12000000

def touch (a b : Side) :=
  if ∃ j, a.hit j * b.hit j ≠ 0 then 1 else 0

def budget (z : Side) (F : List Side) :=
  F.any fun a => decide (touch z a = 0 ∧ duos (F.erase a) touch ≤ 3)

def twiceLine (x y z : Side) := [x,x,y,y,z,z]

def model (H : List Side) :=
  decide (H.Perm (twiceLine (.one 0) (.one 1) (.omitOne 2))) ||
  decide (H.Perm (twiceLine (.one 0) (.one 2) (.omitOne 1))) ||
  decide (H.Perm (twiceLine (.one 1) (.one 2) (.omitOne 0))) ||
  decide (H.Perm (twiceLine (.omitOne 0) (.omitOne 1) (.omitOne 2)))

def allowed (z : Side) (F : List Side) :=
  F.all (fun b => decide (z=b)) || model (z::F)

def checkSix (z : Side) (F : List Side) :=
  tests.any (fun p => useful ((z::F).filter (focus p))) || allowed z F || budget z F

def idx : Side → Nat
  | .one i => i.val
  | .omitOne i => i.val + 3

def alphabet : List Side :=
  [.one 0,.one 1,.one 2,.omitOne 0,.omitOne 1,.omitOne 2]

def sortedRows : Nat → Nat → List (List Side)
  | 0, _ => [[]]
  | n+1, k => (alphabet.filter (fun s => decide (k ≤ idx s))).flatMap
      (fun b => (sortedRows n (idx b)).map (b :: ·))

private theorem alpha (s : Side) : s ∈ alphabet := by
  cases s with | one i | omitOne i => revert i;decide

private theorem collect {α : Type} (g : α → Side) (L : List α) (k : Nat)
    (h : ∀ x ∈ L, k ≤ idx (g x))
    (p : L.Pairwise (fun a b => decide (idx (g a) ≤ idx (g b)) = true)) :
    L.map g ∈ sortedRows L.length k := by
  induction L generalizing k with
  | nil => simp [sortedRows]
  | cons a L ih =>
    obtain ⟨f,q⟩ := List.pairwise_cons.mp p
    rw [List.map_cons,List.length_cons,sortedRows]
    apply List.mem_flatMap.mpr
    refine ⟨g a, List.mem_filter.mpr ⟨alpha _,decide_eq_true (h a (List.mem_cons_self ..))⟩,
      List.mem_map.mpr ⟨L.map g,?_,rfl⟩⟩
    exact ih _ (fun b m => of_decide_eq_true (f b m)) q

private theorem checkedSix :
    alphabet.all (fun z => (sortedRows 5 0).all (checkSix z)) = true := by
  decide +kernel

theorem sixTable {α : Type} (z : Side) (g : α → Side) (L : List α) (k : L.length = 5) :
    ∃ M : List α, M.Perm L ∧ checkSix z (M.map g) = true := by
  let le (a b : α) := decide (idx (g a) ≤ idx (g b))
  have o : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp [le];intro a b c;omega
  have v : ∀ a b, (le a b || le b a) = true := by simp [le];intro a b;omega
  have r := collect g _ 0 (fun _ _ => Nat.zero_le _) (List.pairwise_mergeSort o v L)
  have p := List.mergeSort_perm L le
  rw [p.length_eq,k] at r
  exact ⟨_,p,List.all_eq_true.mp (List.all_eq_true.mp checkedSix z (alpha z)) _ r⟩

end Ternary.DawnFind
