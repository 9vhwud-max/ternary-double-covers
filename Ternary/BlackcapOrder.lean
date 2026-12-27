import Ternary.BlackcapTray

/-! Simultaneously sorting several parallel sheets. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

/-- Read the old coordinates at the new labels. -/
structure Order3 where
  atOld : Ink → Ink
  inj : ∀ {a b : Ink}, atOld a=atOld b → a=b

def tripleAt {α : Type} (a b c : α) (i : Ink) : α :=
  if i=0 then a else if i=1 then b else c

def rising (f : Ink → Nat) := f 0≤f 1 ∧ f 1≤f 2

def labels (a b c : Ink) (h : a≠b ∧ a≠c ∧ b≠c) : Order3 where
  atOld := tripleAt a b c
  inj := by
    have : ∀ (x y z i j : Ink), x≠y ∧ x≠z ∧ y≠z →
        tripleAt x y z i=tripleAt x y z j → i=j := by decide +kernel
    exact fun {_ _} => this a b c _ _ h

theorem arrange (f : Ink → Nat) : ∃ s : Order3, rising (fun i => f (s.atOld i)) := by
  have h : ∀ a b c : Ink, a≠b → a≠c → b≠c → f a ≤ f b → f b ≤ f c →
      ∃ s : Order3, rising (fun i => f (s.atOld i)) := by
    intro a b c p q r u v
    exact ⟨labels a b c ⟨p,q,r⟩,u,v⟩
  by_cases e : f 0≤f 1
  · by_cases d : f 1≤f 2
    · exact h 0 1 2 (by decide) (by decide) (by decide) e d
    by_cases g : f 0≤f 2
    · exact h 0 2 1 (by decide) (by decide) (by decide) g (by omega)
    exact h 2 0 1 (by decide) (by decide) (by decide) (by omega) e
  by_cases d : f 0≤f 2
  · exact h 1 0 2 (by decide) (by decide) (by decide) (by omega) d
  by_cases g : f 1≤f 2
  · exact h 1 2 0 (by decide) (by decide) (by decide) g (by omega)
  exact h 2 1 0 (by decide) (by decide) (by decide) (by omega) (by omega)

theorem Order3.sum (s : Order3) (f : Ink → Nat) :
    sum3 (fun a => f (s.atOld a))=sum3 f := by
  have h : ∀ a b : Ink, a≠b → s.atOld a ≠ s.atOld b := fun _ _ n e => n (s.inj e)
  rw [shuffled f (h 1 0 (by decide)) (h 2 0 (by decide)) (h 1 2 (by decide))]
  rfl

def Order3.back (s : Order3) (i : Ink) :=
  if s.atOld 0=i then (0:Ink) else if s.atOld 1=i then 1 else 2

theorem Order3.undo (s : Order3) (x : Ink) : s.atOld (s.back x)=x := by
  have ht : ∀ a b c y : Ink, a≠b → a≠c → b≠c → a≠y → b≠y → c=y := by decide +kernel
  unfold back
  split
  · assumption
  split
  · assumption
  apply ht (s.atOld 0) (s.atOld 1) (s.atOld 2) x <;>
    first | assumption | (intro e; have q := s.inj e; revert q; decide)

theorem Order3.move (s : Order3) (x y : Ink) :
    allow (s.back x) y=allow x (s.atOld y) := by
  have e : s.back x=y ↔ x=s.atOld y :=
    ⟨fun h => (s.undo x).symm.trans (congrArg s.atOld h),fun h => s.inj ((s.undo x).trans h)⟩
  simp only [allow,e]

def relabel (s t : Order3) (A : Map2) : Map2 := fun x y => A (s.atOld x) (t.atOld y)
def renameWords (s t : Order3) (l : List LetterPair) :=
  l.map (fun w => (s.back w.1,t.back w.2))

theorem read_relabel (s t : Order3) (l : List LetterPair) :
    sheet (renameWords s t l)=relabel s t (sheet l) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    funext x y
    simp only [renameWords,List.map_cons,sheet_cons,Order3.move]
    unfold renameWords at ih
    rw [ih]
    simp [relabel,sheet_cons]

end Ternary.Blackcap
