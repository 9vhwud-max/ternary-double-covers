import Ternary.FoldRays
import Ternary.FoldPay

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Active.Wheel
private theorem singletonMass {d : Nat} (w : Window d)
    (q : ∀ i, axis w i ≠ none) : ∃ a, ∀ g, mass w g = g a := by
  induction d with
  | zero => exact ⟨(),fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨p,m⟩ := ih w.2 (fun i => q i.succ)
    have n : w.1 ≠ none := q 0
    obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp n
    refine ⟨(v,p),fun g => ?_⟩
    rw [mass,e]; exact m (fun t => g (v,t))

theorem ordinary (w : Window 5) (q : ∀ i, axis w i ≠ none) : count L (at5 w) ≤ 2 := by
  obtain ⟨a,hm⟩ := singletonMass w q
  have u : count tiles w ≤ mass w (tally tiles) := by
    rw [mass_tally]
    apply total_le;intro t _
    exact Nat.mod_le _ _
  rw [sync,N,hm]
  rw [hm] at u
  have := tileBound a
  unfold pad;omega

def Flat (w : Window 6) :=
  axis w 0 = none ∧ ∀ i : Fin 5, axis w i.succ ≠ none

theorem flatLight {w : Window 6} (p : Flat w) : count L w ≤ 2 := by
  have q : w.1 = none := p.1
  have e : w = at5 w.2 := by
    exact Prod.ext q rfl
  rw [e]; exact ordinary _ p.2

theorem noZero : ¬Gold L 0 x := by
  intro g;have := (step_gold g).1
  rw [←central 0] at this;exact dead _ _ this

theorem fromX (i : Fin 5) : axis x i.succ = some 0 := by revert i;decide +kernel

theorem stay {w : Window 6} {i : Fin 6} (a : Flat w) (n : i≠0) (v : Fin 3) :
    Flat (put w i (some v)) := by
  refine ⟨by rw [axis_put_other _ _ _ _ n];exact a.1,?_⟩
  intro j;by_cases e : i=j.succ
  · subst i;rw [axis_put_self];exact Option.some_ne_none _
  rw [axis_put_other _ _ _ _ e];exact a.2 j

theorem startFlat : Flat x := by
  refine ⟨rfl,fun j => ?_⟩;rw [fromX];exact Option.some_ne_none _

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

end Ternary.FoldEx
