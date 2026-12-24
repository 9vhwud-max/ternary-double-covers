import Ternary.ThornResult

/-! Only one opposite pair can survive the residual tests and blank-row prices. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


/-- The seven possible lane words still include partial assignments which
cannot occur together.  A direction with no singleton receives at most one
unit in the opposite pair. -/
theorem tips : tails wished (leastWidth wished)=[0,256,1,258,514,515,1027] := by decide +kernel

theorem blank {p : Part} (h : Seen wished p) (m : p.n wished + 2*leastWidth wished ≤ wished.rSum) :
    (p.a.1=0 → p.a.2≤1) ∧ p.a.2≠3 := by
  have s := h.ticket (by decide +kernel) m
  rw [tips] at s
  have b := h.pieces
  simp only [Part.fits,wished,Col.fits] at b
  simp only [List.mem_cons,List.not_mem_nil,or_false,Part.see,Part.l,Part.r,
    fullView,joinedView,joinView,offset] at s
  omega

def Light (p : Part) : Prop := (p.a.1=0 → p.a.2≤1) ∧ p.a.2≠3

theorem lights {p q r : Part} (h : Shared wished p q r) : Light p ∧ Light q ∧ Light r := by
  have := h.rows0.low; have := h.rows1.low; have := h.rows2.low
  have e := h.width
  exact ⟨blank h.rows0 (by omega),blank h.rows1 (by omega),blank h.rows2 (by omega)⟩

def tip0 := shape 0 3 0 0 0 0 4 4
def tip1 := shape 0 0 3 0 0 4 0 4
def tip2 := shape 0 0 0 4 3 0 0 4

def cash (i j k u v : Nat) :=
  3 ≤ i+room 0 i j u+room 0 i k v

theorem star_match {x y z a b c : Nat} (s : x+y+z=3) (t : a+b+c=4)
    (i : x≠1) (j : y≠1) (k : z≠1)
    (u : (x=0 → a≤1) ∧ a≠3) (v : (y=0 → b≤1) ∧ b≠3) (w : (z=0 → c≤1) ∧ c≠3)
    (f : cash x y z c b) (g : cash y x z c a) :
    (x=3 ∧ y=0 ∧ z=0 ∧ a=4 ∧ b=0 ∧ c=0) ∨
    (x=0 ∧ y=3 ∧ z=0 ∧ a=0 ∧ b=4 ∧ c=0) ∨
    (x=0 ∧ y=0 ∧ z=3 ∧ a=0 ∧ b=0 ∧ c=4) := by
  have h {x y z a b c : Nat} (t : a+b+c=4)
      (i : x=3) (j : y=0) (k : z=0)
      (n : a≠3) (v : b≤1) (w : c≤1) (g : cash y x z c a) : a=4 := by
    subst x y z
    unfold cash room at g
    split at g <;> split at g <;> omega
  have r : ∀ i j k u v, cash i j k u v → cash i k j v u :=
    fun _ _ _ _ _ e => by unfold cash at e ⊢; omega
  rcases (show (x=3 ∧ y=0 ∧ z=0) ∨ (y=3 ∧ x=0 ∧ z=0) ∨ (z=3 ∧ x=0 ∧ y=0) by omega)
      with ⟨d,e,l⟩|⟨d,e,l⟩|⟨d,e,l⟩
  · have := h t d e l u.2 (v.1 e) (w.1 l) g; omega
  · have := h (a:=b) (b:=a) (c:=c) (by omega) d e l v.2 (u.1 e) (w.1 l) f; omega
  · have := h (a:=c) (b:=a) (c:=b) (by omega) d e l w.2 (u.1 e) (v.1 l) (r _ _ _ _ _ f); omega

end Ternary.Thorn
