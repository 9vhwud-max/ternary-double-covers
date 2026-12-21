import Ternary.RingTable

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {a : Fin 6} {M : Fin 5 → Fin 5}

def CodeAt (L : List (Box d)) (x : Window d) (b c : Box d)
    (f : Fin 5 → Fin d) (k : Fin 5) :=
  ∃ t, Wing L x b c f t ∧
    ∀ u v : Fin 3, (u=1 ∨ u=2) → (v=1 ∨ v=2) → k = hitCode u v →
      Ink x b c t (f 2) u ∧ Ink x b c t (f 4) v

theorem encode5 (h : Peak L x b c) (w : Wheel L x b f) (p : WideAt L x b c f) :
    ∃ k, k ≠ 4 ∧ CodeAt L x b c f k := by
  obtain ⟨t,m⟩ := p
  have get (i) : ∃ v : Fin 3, (v=1 ∨ v=2) ∧ Ink x b c t (f i) v := by
    rcases (m.choice h w i).2 with v|v
    · exact ⟨1,.inl rfl,v⟩
    exact ⟨2,.inr rfl,v⟩
  obtain ⟨u,p,a⟩ := get 2
  obtain ⟨v,q,z⟩ := get 4
  have inv : ∀ u v j l : Fin 3, (u=1 ∨ u=2) → (v=1 ∨ v=2) → (j=1 ∨ j=2) →
      (l=1 ∨ l=2) → hitCode u v=hitCode j l → u=j ∧ v=l := by decide +kernel
  refine ⟨hitCode u v,by unfold hitCode; split <;> split <;> decide,t,m,?_⟩
  intro i j hi hj ne
  obtain ⟨rfl,rfl⟩ := inv _ _ _ _ p q hi hj ne
  exact ⟨a,z⟩

theorem code_mark (h : Peak L x b c) (w : Wheel L x b f)
    (p : Plot x b c f (digits a) y)
    (m : CodeAt L x b c (rot f r) (desired a r)) :
    ∃ t, Wing L x b c (rot f r) t ∧ t ∈ atPoint L y := by
  obtain ⟨t,m,z⟩ := m
  have side := z _ _ (digitNZ a (r+2)) (digitNZ a (r+4)) rfl
  refine ⟨t,m,Plot.hit p m.1 (fun i no => m.out _ ⟨no _,no _,no _⟩) ?_⟩
  have facts (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=3) :
      Ink x b c t (f (r+i)) (digits a (r+i)) := by
    have l := m.bits h (w.spin r) i hi
    rcases digitNZ a (r+i) with v|v
    · rw [v];exact l.1
    rw [v];exact l.2
  intro j
  have eq : j=r+0 ∨ j=r+1 ∨ j=r+2 ∨ j=r+3 ∨ j=r+4 :=
    (by decide +kernel : ∀ j r : Fin 5, j=r+0 ∨ j=r+1 ∨ j=r+2 ∨ j=r+3 ∨ j=r+4) j r
  rcases eq with rfl|rfl|rfl|rfl|rfl
  · exact facts 0 (by decide)
  · exact facts 1 (by decide)
  · exact side.1
  · exact facts 3 (by decide)
  exact side.2

private theorem inkOne (m : t ∈ atPoint L x) (i : Fin d) :
    edge (axis t i) (switch (axis t i) (axis x i)) = 1 := by
  have q := at_side (Free.Cross.move m i) i
  unfold Chart.flip at q;rw [axis_put_self] at q;exact q

theorem extraSeed {Y : Fin 6 → Window d} (h : Peak L x b c) (w : Wheel L x b f)
    (p : ∀ a, Plot x b c f (digits a) (Y a)) (na : a ≠ 2) (nb : a ≠ 3) :
    ∃ t, t ∈ atPoint L (Y a) ∧ ∀ r u, Wing L x b c (rot f r) u → u ≠ t := by
  obtain ⟨y,z⟩ := draw w c (stripe 0)
  let v := fun i : Fin 3 => if i=0 then y else if i=1 then Y 0 else Y 1
  have q : Bar x b c f v := by
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact z
    · exact p 0
    exact p 1
  obtain ⟨⟨t,l,_,mt⟩,⟨s,k,_,ms⟩⟩ := q.seeds h w
  have fresh0 (r) (u) (m : Wing L x b c (rot f r) u) : u ≠ b ∧ u ≠ c := by
    have y := fresh h.pair ((w.spin r).sep (by decide : (0:Fin 5)≠1)) m.2.1
    exact ⟨y.1,y.2.1⟩
  rcases (show a=0 ∨ a=1 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨t,mt,fun r u m => m.old h (w.spin r) _ _ l⟩
  · exact ⟨s,ms,fun r u m => m.old h (w.spin r) _ _ k⟩
  · exact ⟨b,(p 4).hit (Carrier.marked.mp h.pair.2.1).1 (fun i _ => at_side h.pair.2.1 i)
      (fun i => inkOne h.pair.2.1 _),fun r u m => (fresh0 r u m).1⟩
  exact ⟨c,(p 5).hit (Carrier.marked.mp h.pair.2.2.1).1 (fun i _ => at_side h.pair.2.2.1 i)
    (fun i => inkOne h.pair.2.2.1 _),fun r u m => (fresh0 r u m).2⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
