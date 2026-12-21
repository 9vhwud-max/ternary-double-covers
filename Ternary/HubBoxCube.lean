import Ternary.HubBoxCycle

/-! A triple used by both orientations forces all eight binary corners. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

variable {k : Fin d} {t : Box d}

private theorem last_mark (m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (jk : j ≠ k) (ki : k ≠ i) :
    edge (axis t k) (switch (axis b k) (axis x k)) = 1 := by
  have a := at_side m k
  unfold Chart.flip at a
  rw [axis_put_self,axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm] at a
  exact a

private theorem all_mark (m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (l : Fin d) (u : l=i ∨ l=j ∨ l=k) :
    edge (axis t l) (switch (axis b l) (axis x l)) = 1 := by
  have z := last_mark m jk ki
  rw [flip_comm b x i j, flip_comm b (flip b x j) i k] at m
  have a := last_mark m ki ij
  rw [flip_comm b x j k, flip_comm b (flip b x k) j i] at m
  have r := last_mark m ij jk
  rcases u with rfl|rfl|rfl <;> assumption

private theorem wide (s t r : Side) (u : Cut) (a : isPair s = 1) (b : isPair t = 1)
    (ne : s ≠ t) (p : edge s u = 1) (q : edge t u = 1)
    (m : edge r (switch s u) = 1) (n : edge r (switch t u) = 1) : isPair r = 1 := by
  cases s <;> cases t <;> try contradiction
  cases r
  · rename_i i j k; cases u
    · revert i j k; decide +kernel
    rename_i l;revert i j k l;decide +kernel
  rfl

private theorem step (m : t ∈ atPoint L x) (o : Cut) (i : Fin d)
    (q : edge (axis t i) o = 1) : t ∈ atPoint L (put x i o) := by
  obtain ⟨u,h⟩ := Carrier.marked.mp m
  have v := carried (i:=i) (x:=x) (u:=axis x i) u (by rw [put_back,h])
  exact Carrier.marked.mpr ⟨u,(in_line (List.mem_filter.mp v).2 o).trans q⟩

def Cube (L : List (Box d)) (x : Window d) (b c t : Box d) (i j k : Fin d) :=
  ∀ r s v : Box d, (r=b ∨ r=c) → (s=b ∨ s=c) → (v=b ∨ v=c) →
    t ∈ atPoint L (flip v (flip s (flip r x i) j) k)

theorem together (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (m : t ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    (∀ l, l=i ∨ l=j ∨ l=k → isPair (axis t l) = 1) ∧ Cube L x b c t i j k := by
  have e (l : Fin d) (hl : l=i ∨ l=j ∨ l=k) (r : Box d) (hr : r=b ∨ r=c) :
      edge (axis t l) (switch (axis r l) (axis x l)) = 1 := by
    rcases hr with rfl|rfl
    · exact all_mark a ij jk ki _ hl
    · exact all_mark m ij jk ki _ hl
  constructor
  · intro l hl
    have g : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
    obtain ⟨sb,sc,ne⟩ := p.sides cov (step_gold g)
    exact wide _ _ _ _ sb sc ne (at_side p.2.1 l) (at_side p.2.2.1 l)
      (e l hl b (.inl rfl)) (e l hl c (.inr rfl))
  intro r s v hr hs hv
  have a1 := step a _ i (e _ (.inl rfl) r hr)
  have a2 := step a1 _ j (e _ (.inr (.inl rfl)) s hs)
  have a3 := step a2 _ k (e _ (.inr (.inr rfl)) v hv)
  unfold Chart.flip at a3 ⊢
  rw [put_comm _ k i _ _ ki,put_comm _ k j _ _ jk.symm,put_twice,
    put_comm _ j i _ _ ij.symm,put_twice,put_twice] at a3
  rw [axis_put_other _ j k _ jk,axis_put_other _ i k _ ki.symm,axis_put_other _ i j _ ij]
  exact a3

theorem two_sided (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k)) :
    ∃ t s, t ∈ atPoint L (flip b (flip b (flip b x i) j) k) ∧
      s ∈ atPoint L (flip c (flip c (flip c x i) j) k) ∧
      (∀ l, edge (axis t l) (axis x l) = 0 ↔ l = i ∨ l = j ∨ l = k) ∧
      (∀ l, edge (axis s l) (axis x l) = 0 ↔ l = i ∨ l = j ∨ l = k) ∧
      (t = s → (∀ l, l=i ∨ l=j ∨ l=k → isPair (axis t l) = 1) ∧ Cube L x b c t i j k) := by
  obtain ⟨t,mt,cut⟩ := cycle_box cov w p n rb rc qb qc hi hj hk ij jk ki u v z
  obtain ⟨s,ms,cs⟩ := cycle_box cov w p.swap n rc rb qc qb hi hk hj ki.symm jk.symm ij.symm
    (opposed cov w p n rb rc qb qc hk hi ki z)
    (opposed cov w p n rb rc qb qc hj hk jk v)
    (opposed cov w p n rb rc qb qc hi hj ij u)
  rw [flip_comm c (flip c x i) k j] at ms
  refine ⟨t,s,mt,ms,cut,fun l => (cs l).trans (by grind),?_⟩
  rintro rfl
  exact together cov p hi hj hk ij jk ki mt ms

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
