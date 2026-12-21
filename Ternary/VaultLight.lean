import Ternary.VaultRays
import Ternary.VaultZero

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Active.Wheel
abbrev Flat := FoldEx.Flat

theorem flatLight {w : Window 6} (p : Flat w) : count L w ≤ 2 := quietSlice p.1

theorem noZero : ¬Gold L 0 x := by
  intro g;have := (step_gold g).1
  rw [←central 0] at this;exact dead _ _ this

theorem stay {w : Window 6} {i : Fin 6} (a : Flat w) (n : i≠0) (v : Fin 3) :
    Flat (put w i (some v)) := FoldEx.stay a n v

theorem startFlat : Flat x := FoldEx.startFlat

theorem nearZero {w : Window 6} (p : Purse.Hit L x w) : False := by
  obtain ⟨high,i,j,gi,gj,_,a,d,rfl⟩ := p
  have ki : i ≠ 0 := fun e => noZero (e ▸ gi)
  have kj : j ≠ 0 := fun e => noZero (e ▸ gj)
  exact (by decide : ¬(4:Nat)≤2) (Nat.le_trans high (flatLight (stay (stay startFlat ki a) kj d)))

private theorem fixedFlat {w : Window 6} (p : ∀ i, axis w i = axis x i ∨
      (axis x i ≠ none ∧ axis w i ≠ none)) : Flat w := by
  constructor
  · exact (p 0).elim (fun e => e) (fun a => (a.1 rfl).elim)
  intro i;exact (p i.succ).elim (fun e => e.symm ▸ startFlat.2 i) And.right

theorem dry3 {w : Window 6} (q : Purse.Tri L x w) : count L w ≤ 2 := by
  obtain ⟨_,_,i,j,k,_,_,_,_,_,_,p⟩ := q
  apply flatLight;apply fixedFlat;intro r
  by_cases a : r=i ∨ r=j ∨ r=k
  · have u := (p r).1 a;exact .inr ⟨u.1,u.2.1⟩
  exact .inl ((p r).2 a)

theorem dry4 {w : Window 6} (q : Purse.Quad L x w) : count L w ≤ 2 := by
  obtain ⟨i,_,p⟩ := q
  apply flatLight;apply fixedFlat;intro r
  by_cases a : Gold L r x ∧ r≠i
  · have u := (p r).1 a;exact .inr ⟨u.1,u.2.1⟩
  exact .inl ((p r).2 a)

theorem dry5 {w : Window 6} (p : Purse.Far L x w) : count L w ≤ 2 := by
  apply flatLight;apply fixedFlat;intro r
  by_cases a : Gold L r x
  · have u := (p r).1 a;exact .inr ⟨u.1,u.2.1⟩
  exact .inl ((p r).2 a)

end Ternary.VaultEx
