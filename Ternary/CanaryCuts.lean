import Ternary.CanaryMeet

/-! All three minimum labels, or two and one neighbour, always come from the same two marginal vectors. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
def old (L : List (Box 5)) (i j k l : Fin 5) : Seat :=
  ⟨C L 0,outside L i j k l⟩

def fresh (L : List (Box 5)) (s i j k l : Fin 5) : Seat :=
  ⟨Xi L s,inside L s i j k l⟩

def column (L : List (Box 5)) (s : Fin 5) (a b c d : Fin 4) (v : Z) :=
  sample (restrictList L s v) a b c d

def Passage (p q : Seat) : Prop :=
  ∃ x y z, Meet p q x y z ∧ Real x ∧ Real y ∧ Real z

theorem observed (L : List (Box 5)) (f : Five s i j k l)
    {a b c d : Fin 4} (ai : Keeps s i a) (bj : Keeps s j b)
    (ck : Keeps s k c) (dl : Keeps s l d) :
    Meet (old L i j k l) (fresh L s i j k l)
      (column L s a b c d 0) (column L s a b c d 1) (column L s a b c d 2) :=
  ⟨⟨Wren.empty_faces L s,one_cut L s 0,one_cut L s 1,one_cut L s 2⟩,
    actual L (focus f) ai bj ck dl⟩

theorem passage (h : Double L) (f : Five s i j k l) :
    Passage (old L i j k l) (fresh L s i j k l) := by
  obtain ⟨d,a,b,c,dl,ai,bj,ck,ad,ab,ac,db,dc,bc,_⟩ := Zinc.remaining (focus f)
  have v := Zinc.frame_intro ab ac ad bc db.symm dc.symm
  have t (w : Z) := real (restrict_double h s w) v
  exact ⟨_,_,_,observed L f ai bj ck dl,t 0,t 1,t 2⟩

theorem Passage.tested (h : Passage p q) : gate p q=true := by
  obtain ⟨x,y,z,t,a,b,c⟩ := h
  exact t.open_gate a b c

def paid (p q : Seat) := bill p+2*bill q

theorem Passage.low (h : Passage p q) : ∃ n, paid p q=138+8*n := by
  obtain ⟨x,y,z,t,a,b,c⟩ := h
  obtain ⟨u,h1⟩ := a.start
  obtain ⟨v,h2⟩ := b.start
  obtain ⟨w,h3⟩ := c.start
  exact ⟨u+v+w,by unfold paid; rw [← t.total,h1,h2,h3];omega⟩

theorem Passage.tidy (h : Passage p q) (v : paid p q=138) :
    ∃ x y z, Meet p q x y z ∧ x∈bank ∧ y∈bank ∧ z∈bank := by
  obtain ⟨x,y,z,t,a,b,c⟩ := h
  obtain ⟨u,h1⟩ := a.start
  obtain ⟨v',h2⟩ := b.start
  obtain ⟨w,h3⟩ := c.start
  unfold paid at v; rw [← t.total] at v
  exact ⟨x,y,z,t,a.tight (by omega),b.tight (by omega),c.tight (by omega)⟩

theorem Passage.near (h : Passage p q) (v : paid p q=146) :
    ∃ x y z, Meet p q x y z ∧ x∈bank ∧ y∈bank ∧ bill z=54 ∧ Real z := by
  obtain ⟨x,y,z,t,a,b,c⟩ := h
  obtain ⟨u,h1⟩ := a.start
  obtain ⟨v',h2⟩ := b.start
  obtain ⟨w,h3⟩ := c.start
  unfold paid at v; rw [← t.total] at v
  by_cases k : bill x=54
  · exact ⟨_,_,_,t.turn,b.tight (by omega),c.tight (by omega),k,a⟩
  by_cases m : bill y=54
  · exact ⟨_,_,_,t.turn.turn,c.tight (by omega),a.tight (by omega),m,b⟩
  exact ⟨_,_,_,t,a.tight (by omega),b.tight (by omega),by omega,c⟩

end Ternary.Canary
