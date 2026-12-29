import Ternary.TrillerDark

/-! A surviving incidence can be taken between unmarked vertices. -/
namespace Ternary.Triller
open Lower Chart
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Rise (b c : Box d) (x y : Window d) :=
  Leads b c x y ∧ ∀ a, Mark b a y → Mark c a y → Dark a y → Dark a x

theorem rise_head {s t : Side} {i : Fin 3} (m : mode s t=some i)
    (b c : Box d) (x : Window d) :
    Rise (d:=d+1) (s,b) (t,c) (none,x) (some i,x) := by
  refine ⟨Forktail.lift m b c x,?_⟩
  rintro ⟨l,a⟩ f _ v
  rw [Forktail.mark] at f
  exact dark_lift f.1 v

theorem dark_tail {l : Side} {u : Cut} (t : Dark a y → Dark a x)
    (v : Dark (d:=d+1) (l,a) (u,y)) : Dark (d:=d+1) (l,a) (u,x) := by
  rcases overlap_cases u l with e|e|e <;> simp only [Dark,oddHit,vol,e] at v ⊢
  · simp
  · simpa only [Dark,oddHit,Nat.one_mul] using t (by simpa only [Dark,oddHit,Nat.one_mul] using v)
  omega

theorem rise_tail (p : Rise b c x y) (s t : Side) (u : Cut) :
    Rise (d:=d+1) (s,b) (t,c) (u,x) (u,y) := by
  refine ⟨Forktail.extend p.1 s t u,?_⟩
  rintro ⟨l,a⟩ f g v
  rw [Forktail.mark] at f g
  exact dark_tail (p.2 _ f.2 g.2) v

end Ternary.Triller
