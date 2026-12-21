import Ternary.SpanMigrate
import Ternary.SpanSix

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

noncomputable def colour5 (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (t : Box d) (i : Fin 5) : Fin 3 :=
  if Ink x b c t (f i) 1 then (if Ink x b c t (f i) 2 then 0 else 1) else 2

private theorem freeI (r) : Span.mask (colour5 x b c f) t r = true ↔
    Ink x b c t (f r) 1 ∧ Ink x b c t (f r) 2 := by
  unfold Span.mask colour5;split <;> (try split) <;> simp_all

private theorem accepts (r) {l : Fin 3} (p : l=1 ∨ l=2)
    (m : Ink x b c t (f r) l) : Span.match1 (colour5 x b c f t r) l = 1 := by
  rcases p with rfl|rfl <;> unfold Span.match1 colour5 <;> split <;> (try split) <;> simp_all

private theorem usable (h : Peak L x b c) (w : Wheel L x b f)
    (nos : ¬Spans L x b c (rot f r)) (mt : t ∈ L) (e : PassAt x b c t (rot f r) v) :
    Span.ok (Span.mask (colour5 x b c f) t) r = true := by
  let m := Span.mask (colour5 x b c f) t
  have outer (i : Fin 5) (z : CrossBit x b c t (rot f r i)) : m (r+i) = false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have y := (freeI _).mp a
    unfold CrossBit rot at z;grind
  have no : ¬ (m r = true ∧ m (r+1) = true ∧ m (r+3) = true) := by
    intro g
    apply nos
    apply recovered h (w.spin r) mt e.1
    intro i k
    apply (switch_test h ((w.spin r).gold i) t).1.mp
    apply (freeI (f:=f) (r+i)).mp
    change m (r+i) = true
    rcases k with rfl|rfl|rfl
    · rw [(by decide +kernel : ∀ u : Fin 5, u+0=u) r];exact g.1
    · exact g.2.1
    exact g.2.2
  change Span.ok m r = true
  simp [Span.ok,outer 2 e.1.2.1,outer 4 e.1.2.2]
  grind

private theorem selectNew (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :
    ∃ D : List (Box d), D.Nodup ∧ ∀ t, t ∈ D ↔ t ∈ L ∧ NewBox x b c t f := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons t l ih =>
    obtain ⟨D,n,m⟩ := ih
    by_cases k : t ∈ D
    · refine ⟨D,n,fun u => ?_⟩;have := (m t).mp k
      rw [m,List.mem_cons];grind
    by_cases a : NewBox x b c t f
    · refine ⟨t::D,List.nodup_cons.mpr ⟨k,n⟩,fun u => ?_⟩
      rw [List.mem_cons,List.mem_cons,m];grind
    refine ⟨D,n,fun u => ?_⟩
    rw [m,List.mem_cons];grind

/-- Joint, not five independent existential choices. -/
theorem sixNew (h : Peak L x b c) (w : Wheel L x b f)
    (nos : ∀ r, ¬Spans L x b c (rot f r)) (cover : ∀ r, Shaded L x b c (rot f r)) :
    ∃ D : List (Box d), D.Nodup ∧ (∀ t ∈ D, t ∈ L ∧ NewBox x b c t f) ∧ 6 ≤ D.length := by
  obtain ⟨D,n,m⟩ := selectNew L x b c f
  refine ⟨D,n,fun _ => (m _).mp,Span.six (p:=colour5 x b c f) ?_⟩
  intro r i j k hi hj hk
  let v : Fin 5 → Fin 3 := row5 i j 1 k 1
  have hv : Binary v := by
    intro l;rcases fiveCases l with rfl|rfl|rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact .inl rfl
    · exact hk
    exact .inl rfl
  obtain ⟨t,a,z,u⟩ := cover r v hv
  have s0 : Ink x b c t (f r) i := by
    have l : Ink x b c t (f (r+0)) i := u.2 0 (.inl rfl)
    rwa [(by decide +kernel : ∀ p : Fin 5, p+0=p) r] at l
  have s1 : Ink x b c t (f (r+1)) j := u.2 1 (.inr (.inl rfl))
  have s3 : Ink x b c t (f (r+3)) k := u.2 3 (.inr (.inr rfl))
  refine ⟨t,(m t).mpr ⟨a,z.back⟩,?_⟩
  simp only [Span.hit,usable h w (nos r) a u,ite_true,accepts _ hi s0,accepts _ hj s1,
    accepts _ hk s3,Nat.one_mul]

theorem sixThin (h : Peak L x b c) (w : Wheel L x b f)
    (conditions : ∀ r, ¬Spans L x b c (rot f r) ∧ Clear3 L x b c (rot f r) ∧
      ThinWing L x b c (rot f r)) :
    ∃ D : List (Box d), D.Nodup ∧ (∀ t ∈ D, t ∈ L ∧ NewBox x b c t f) ∧ 6 ≤ D.length :=
  sixNew h w (fun r => (conditions r).1)
    (fun r => shadeThin h (w.spin r) (conditions r).2.1 (conditions r).2.2)

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
