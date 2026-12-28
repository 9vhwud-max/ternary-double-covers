import Ternary.SonglarkCredit

/-! The shifted counts form a ledger; a zero requires a common spark. -/
namespace Ternary.Songlark
open Lower Chart
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
theorem book (q : Model f A M) : Ledger (family f A) (toll f A M) := by
  constructor
  · intro X Y r
    unfold toll weight
    rw [r.length_eq,mass_perm f A r,mass_perm f M r]
  · exact fun r e => balance q r e
  intro X r h
  have y := funded q r
  rw [yes h] at y
  unfold toll;omega

theorem no_new {B : Pool (Fin n)} (h : ¬Spark B X) (i : Fin n) (a : Fin 3) :
    ¬Spark B ((i,some a)::X) := by
  rintro ⟨j,m,z⟩
  apply h
  refine ⟨j,?_,?_⟩
  · simpa using m
  intro v
  obtain ⟨x,b,t,w⟩ := z v
  exact ⟨x,b,t,fun e g => w e (List.mem_cons_of_mem _ g)⟩

theorem positive {X : Path (Fin n)} (q : Model f A M) (r : Valid X) (h : ¬Spark (family f A) X) :
    1≤toll f A M X := by
  have m := length_le r
  by_cases w : X.length=n
  · have z := (finish q r w).2 h
    unfold toll weight
    rw [show n-X.length=0 by omega,Nat.pow_zero]
    omega
  obtain ⟨i,e⟩ := can_grow (X:=X) (by omega)
  have y := positive q (valid_more r e (some 0)) (no_new h i 0)
  have := edge_price (book q) r e (some 0)
  omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem arrows (f : Fin n → Fin d) (A : List (Box d)) (i j : Fin n) :
    Arrow (family f A) i j ↔ Joint A (f i) (f j) := by
  constructor
  · intro r v
    obtain ⟨x,t,e⟩ := r v
    obtain ⟨⟨b,hb,rfl⟩,w⟩ := on_star.mp t
    exact ⟨b,hb,e,w⟩
  intro t v
  obtain ⟨b,hb,e,w⟩ := t v
  exact ⟨read f b,on_star.mpr ⟨⟨b,hb,rfl⟩,w⟩,e⟩

theorem board (q : Model f A M) (c : ∀ i, toll f A M [(i,none)]≤5) :
    Board (family f A) (toll f A M) :=
  ⟨book q,c,fun r _ h => positive q r h⟩

end Ternary.Songlark
