import Ternary.DuskywingFront

/-! Half bound for clean appearances of an actual intersection. -/
namespace Ternary.Duskywing
open Lower Chart
set_option maxHeartbeats 3780000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem invariant (r : Apex L b c a x) : Stable (plan b c) (Clean L b c) (Facet b c a) := by
  obtain ⟨_,_,m,_,i,j,_,_⟩ := r
  rintro y z p ⟨l,t⟩ ⟨k,w⟩ f
  have v := fixed t w p
  have e := t.2.2.2.2.2.2.2 a m i j (.inl f.2.1)
  rw [e,← v]
  exact w.2.2.2.2.2.2.1

theorem clean_mark (p : Clean L b c x) : Mark b c x := by
  obtain ⟨a,_,_,_,_,_,_,f,_⟩ := p
  exact f.1

theorem ind_mark (b c : Box d) : ind (Mark b c)=fun x => lit x b c := by
  funext x
  unfold ind Mark lit
  split <;> omega

theorem clean_half (h : Double L) (b c : Box d) :
    2*census 1 1 (ind (Clean L b c))≤2^d*adj b c := by
  rw [← amount,← ind_mark]
  apply Hawkowl.bound (plan b c) (fun _ v => clean_mark v)
    (fun _ _ p v => (joint p (clean_mark v)).1)
  rintro x ⟨a,t⟩
  have z := invariant t
  obtain ⟨u,v,w,e,f,g,l,_⟩ := t
  exact ⟨Facet b c a,l,pinned l (apart (Sandgrouse.partial_of_full h) u v w e f g),z⟩

end Ternary.Duskywing
