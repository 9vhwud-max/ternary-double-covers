import Ternary.HawfinchSource

/-! An ordering test and an unrestricted size for directed cycles. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def LocalOrder (A : List (Box d)) (f : Fin d → Nat) :=
  ∀ i j k, Rich A i → Rich A j → Rich A k → Traffic A i j k →
    f i < f j ∨ f i < f k

theorem no_core (h : Mixed A M) (hp : A≠[]) (g : ¬∃ R, Network A R) :
    2^d < A.length+M.length :=
  Nat.lt_of_not_ge (fun hn => g (network h hp hn))

theorem delete_order (h : Mixed A M) (hp : A≠[]) {f : Fin d → Nat}
    (q : LocalOrder A f) : 2^d < A.length+M.length := by
  apply no_core h hp
  rintro ⟨R,w⟩
  obtain ⟨a,_,_,_,ha,_⟩ := w.four
  have cap (i : Fin d) (L : List (Fin d)) (hi : i∈L) : f i≤total L f := by
    induction L with
    | nil => cases hi
    | cons b L ih =>
      rw [total_cons]
      rcases List.mem_cons.mp hi with e|e
      · subst b;omega
      have := ih e
      omega
  let g := fun i => total (List.finRange d) f - f i
  have inv (i j : Fin d) (lt : f i<f j) : g j<g i := by
    have := cap j (List.finRange d) (by simp)
    unfold g
    omega
  obtain ⟨i,hi,lo⟩ := least R g ⟨a,ha⟩
  obtain ⟨j,k,hj,hk,ht⟩ := w.local_test i hi
  rcases q _ _ _ (w.rich _ hi) (w.rich _ hj) (w.rich _ hk) ht with e|e
  · exact Nat.not_lt_of_le (lo j hj) (inv _ _ e)
  exact Nat.not_lt_of_le (lo k hk) (inv _ _ e)

/-- Ranks can contain arbitrarily many rich axes. -/
structure Tiered (A : List (Box d)) (f : Fin d → Nat) : Prop where
  down : ∀ i j, Rich A i → Rich A j → Joint A i j → f j≤f i
  once : ∀ i j k, Rich A i → Rich A j → Rich A k → f j=f i → f k=f i →
    Joint A i j → Joint A i k → j=k

theorem cycle_cost (h : Mixed A M) (hp : A≠[]) {f : Fin d → Nat}
    (q : Tiered A f) : 2^d < A.length+M.length := by
  apply no_core h hp
  rintro ⟨R,w⟩
  obtain ⟨a,_,_,_,ha,_⟩ := w.four
  obtain ⟨i,hi,lo⟩ := least R f ⟨a,ha⟩
  obtain ⟨j,k,hj,hk,ne,e,p,t⟩ := w.local_test i hi
  have ri := w.rich i hi
  have rj := w.rich j hj
  have rk := w.rich k hk
  have eq := Nat.le_antisymm (q.down i j ri rj p) (lo _ hj)
  rcases t with t|⟨t,_⟩
  · exact ne (q.once _ _ _ ri rj rk eq (Nat.le_antisymm (q.down i k ri rk t) (lo k hk)) p t)
  have tt := report t
  have le := q.down j k rj rk tt.2
  exact e (q.once _ _ _ rj ri rk eq.symm (Nat.le_antisymm le (by rw [eq];exact lo k hk))
    tt.1 tt.2)

theorem cycle_double (h : Double A) {f : Fin d → Nat} (q : Tiered A f) :
    2^d < A.length := by
  have hm : Mixed A [] := by intro x; rw [h x]; rfl
  by_cases hp : A≠[]
  · exact cycle_cost hm hp q
  exact Hoopoe.fine_double h (fun i _ _ g => by
    obtain ⟨b,hb,_⟩ := g.1
    have := List.ne_nil_of_mem hb
    contradiction)

end Ternary.Hawfinch
