import Ternary.BlackcapRebate

/-! Encoding and recovery of small two-axis incidence tables. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

/-- Nibbles store the nine raw incidence counts. This is used only for
sheets of at most eight words. -/
def block (a b c : Nat) := a+16*(b+16*c)

def pack (A : Map2) :=
  let f (i : Ink) := block (A 0 i) (A 1 i) (A 2 i)
  f 0 + 4096*(f 1+4096*f 2)

def readPage (n : Nat) : Map2 := fun a b => n/16^(a.val+3*b.val)%16

def tag (G : Map2) := G 0 0+2*G 1 0+4*G 0 1+8*G 1 1
def keyOf (A : Map2) := tag (shade2 A)

theorem key_bound (A : Map2) : keyOf A<16 := by
  unfold keyOf tag shade2; omega

theorem layer_bound (l : List LetterPair) (a b : Ink) : sheet l a b≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons w l ih =>
    have e : allow w.1 a*allow w.2 b≤1 := by
      unfold allow; repeat' first | split | decide
    rw [sheet_cons,List.length_cons]; omega

theorem decode {A : Map2} (h : ∀ i j, A i j≤8) : readPage (pack A)=A := by
  have := h 0 0; have := h 1 0; have := h 2 0
  have := h 0 1; have := h 1 1; have := h 2 1
  have := h 0 2; have := h 1 2; have := h 2 2
  funext i j
  rcases ink3 i with rfl|rfl|rfl <;> rcases ink3 j with rfl|rfl|rfl <;>
    simp only [readPage,pack,block,Fin.val_zero,Fin.val_one,show (2:Ink).val=2 by rfl,
      Nat.reduceMul,Nat.reduceAdd,Nat.reducePow] <;> omega

theorem restore (l : List LetterPair) (hl : l.length≤8) :
    readPage (pack (sheet l))=sheet l :=
  decode fun i j => Nat.le_trans (layer_bound l i j) hl

theorem pack_push (w : LetterPair) (l : List LetterPair) :
    pack (sheet (w::l))=pack (sheet [w])+pack (sheet l) := by
  simp only [pack,block,sheet_cons,sheet_zero]; omega

def quartet (a b c d : Nat) := a+2*b+4*c+8*d

theorem binary_step (a b c d e f g h : Fin 2) :
    quartet ((a.val+e.val)%2) ((b.val+f.val)%2) ((c.val+g.val)%2) ((d.val+h.val)%2) =
      quartet a.val b.val c.val d.val ^^^ quartet e.val f.val g.val h.val := by
  revert a b c d e f g h; decide +kernel

theorem bump (a b : Nat) : (a+b)%2=(a%2+b%2)%2 := by omega

theorem key_push (w : LetterPair) (l : List LetterPair) :
    keyOf (sheet (w::l))= keyOf (sheet [w]) ^^^ keyOf (sheet l) := by
  let f (s : List LetterPair) (x y : Ink) : Fin 2 := ⟨sheet s x y%2,by omega⟩
  have he (x y : Ink) : sheet (w::l) x y%2=((f [w] x y).val+(f l x y).val)%2 := by
    unfold f; simp only [sheet_cons,sheet_zero,Nat.add_zero]; exact bump _ _
  unfold keyOf tag shade2
  rw [he,he,he,he]
  exact binary_step (f [w] 0 0) (f [w] 1 0) (f [w] 0 1) (f [w] 1 1)
    (f l 0 0) (f l 1 0) (f l 0 1) (f l 1 1)

end Ternary.Blackcap
