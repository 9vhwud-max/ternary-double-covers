import Ternary.TreehunterGate

/-! Recover the gate of a missing chord and interchange its outer vertices. -/
namespace Ternary.Treehunter
open Lower Chart
set_option maxHeartbeats 4050000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem pivot (h : CometCore.Twice L) (n : count L x=0) (v : Hint L x a b p)
    (u : ¬Mark b p x) : Pivot L x a b p := by
  obtain ⟨y,e,d,z⟩ := v
  have t := z.2.2.2.2.2.2.1
  have m := near_mark e t.1
  rcases e with rfl|e
  · exact False.elim (u t.2.2)
  obtain ⟨k,w⟩ := identify e
  obtain ⟨i,g,l⟩ := w.1
  rw [instruction] at g
  rcases (flip_letter g (Fruitdove.marked.mp m k)).2 with r|r
  · rw [r] at l
    change axis y k=some i at l
    have j := Fruitdove.marked.mp t.2.2 k
    rw [l] at j
    have s := Fruitdove.repair w t.2.2 u
    rw [r] at s
    exact ⟨k,i,y,r,g,Whimbrel.same j s,d,z,
      fun a b v e => follow w v (by rwa [l])⟩
  rw [r,show perm i (some i)=none by simp [perm]] at l
  have s := shrink (reverse_turn w) l r g
  exact False.elim (u (keep_both h n m d z s).2.2)

theorem swing (h : CometCore.Twice L) (n : Thin L y) (z : Apex L a b p y) :
    Apex L a p b y := by
  obtain ⟨i,j,k,n1,n2,n3,r,_⟩ := z
  obtain ⟨c,m⟩ := link h n i k r.2.1
  have u := m.2.2.2.2.2.2.2 b j n1 (Ne.symm n3) (.inl r.1)
  exact u.symm ▸ m

theorem Gate.flip (v : Gate L x a b p k) (h : CometCore.Twice L) : Gate L x a p b k := by
  obtain ⟨i,y,r,s,t,n,z,w⟩ := v
  exact ⟨i,y,r,by rwa [← t],t.symm,n,swing h n z,w⟩

theorem Pivot.flip (v : Pivot L x a b p) (h : CometCore.Twice L) : Pivot L x a p b :=
  let ⟨k,w⟩ := v
  ⟨k,w.flip h⟩

end Ternary.Treehunter
