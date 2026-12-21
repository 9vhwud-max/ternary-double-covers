import Ternary.FoldMajor

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

def Plain5 (t : Box d) (f : Fin 5 → Fin d) := ∀ i, isPair (axis t (f i)) = 1

private def sideAt (b c : Box d) (v : Fin 3) := if v=1 then b else c

private theorem majority (h : Peak L x b c) (w : Wheel L x b f) (no : ¬Spans L x b c f)
    (hv : Binary v) (mt : t ∈ L) (a : Plain5 t f) (z : PassAt x b c t f v)
    (i j k : Fin 5) (cover : ∀ r, Mid r ↔ r=i ∨ r=j ∨ r=k) (eq : v i = v j) :
    Major L x t (sideAt b c (v i)) (sideAt b c (v k)) (f i) (f j) (f k) := by
  have q (r) (m : Mid r) :
      edge (axis t (f r)) (switch (axis (sideAt b c (v r)) (f r)) (axis x (f r))) = 1 := by
    have l := z.2 r m
    rcases hv r with e|e <;> rw [e] at l ⊢ <;> exact l
  refine ⟨mt,?_,q _ ((cover i).mpr (.inl rfl)),?_,q _ ((cover k).mpr (.inr (.inr rfl))),a _,?_⟩
  · intro g u j' k'
    by_cases mem : ∃ r, g=f r
    · obtain ⟨r,rfl⟩ := mem
      have n : ¬Mid r := by
        intro m
        rcases (cover _).mp m with rfl|rfl|rfl <;> contradiction
      have b' : CrossBit x b c t (f r) := by
        unfold Mid at n
        rcases (show r=2 ∨ r=4 by omega) with rfl|rfl
        · exact z.1.2.1
        exact z.1.2.2
      rcases (switch_test h (w.gold r) t).2.1.mp b' with r1|r1
      · exact r1.1
      have := r1.2;have := a r;omega
    exact z.1.1 _ (fun r e => mem ⟨r,e⟩)
  · rw [eq];exact q _ ((cover j).mpr (.inr (.inl rfl)))
  intro d
  apply no
  apply recovered h w mt z.1
  intro r m
  refine ⟨?_,a r⟩
  rcases (cover _).mp m with rfl|rfl|rfl
  · exact d.1
  · exact d.2.1
  exact d.2.2

/-- On a panel-free cycle, a binary corner has just one paired
transmitter. This does not use a light or low-mass assumption. -/
theorem plainUnique (h : Peak L x b c) (w : Wheel L x b f) (no : ¬Spans L x b c f)
    (hv : Binary v) (mt : t ∈ L) (a : Plain5 t f) (z : PassAt x b c t f v)
    (mu : u ∈ L) (a' : Plain5 u f) (z' : PassAt x b c u f v) : t=u := by
  have aux (i j k : Fin 5) (cover : ∀ r, Mid r ↔ r=i ∨ r=j ∨ r=k)
      (ij : i≠j) (jk : j≠k) (ki : k≠i)
      (p : serves L (f j) (flip b x (f i))) (q : serves L (f k) (flip b x (f j)))
      (r : serves L (f i) (flip b x (f k))) (eq : v i = v j) : t=u := by
    have l : sideAt b c (v k)=b ∨ sideAt b c (v k)=c := by unfold sideAt;split <;> simp
    rcases hv i with ei|ei
    · have m := majority h w no hv mt a z i j k cover eq
      have n := majority h w no hv mu a' z' i j k cover eq
      rw [ei] at m n
      exact majorOne m n h (w.gold _) (w.gold _) (w.gold _) (w.sep ij) (w.sep jk)
        (w.sep ki) p q r l
    have m := majority h w no hv mt a z j i k (fun r => by rw [cover];grind) eq.symm
    have n := majority h w no hv mu a' z' j i k (fun r => by rw [cover];grind) eq.symm
    rw [←eq,ei] at m n
    have sw : Peak L x c b := ⟨h.cov,h.cap,h.pair.swap,h.high,h.rc,h.rb,h.qc,h.qb⟩
    have rev {p q : Fin d} := opposed (i:=p) (j:=q) h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc
    exact majorOne m n sw (w.gold _) (w.gold _) (w.gold _) (w.sep ij.symm) (w.sep ki.symm)
      (w.sep jk.symm) (rev (w.gold _) (w.gold _) (w.sep ij) p)
      (rev (w.gold _) (w.gold _) (w.sep ki) r) (rev (w.gold _) (w.gold _) (w.sep jk) q) l.symm
  have uv : v 0=v 1 ∨ v 1=v 3 ∨ v 3=v 0 := by
    have := hv 0;have := hv 1;have := hv 3;omega
  rcases uv with e|e|e
  · exact aux 0 1 3 (fun _ => Iff.rfl) (by decide) (by decide) (by decide)
      (w.arc 0).1 (w.arc 1).2 (w.arc 3).2 e
  · exact aux 1 3 0 (fun _ => by unfold Mid;grind) (by decide) (by decide) (by decide)
      (w.arc 1).2 (w.arc 3).2 (w.arc 0).1 e
  exact aux 3 0 1 (fun _ => by unfold Mid;grind) (by decide) (by decide) (by decide)
    (w.arc 3).2 (w.arc 0).1 (w.arc 1).2 e

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
