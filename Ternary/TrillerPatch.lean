import Ternary.TrillerTip

/-! The packet bound survives stripping of all marked endpoints. -/
namespace Ternary.Triller
open Lower Chart
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Patch (b c a : Box d) (x : Window d) := Facet b c a x ∧ Dark a x

theorem subset_pin {R S : Window d → Prop} {q : Window d} (h : Pin q R)
    (sub : ∀ x, S x → R x) : Pin q S := by
  cases d with
  | zero => exact False.elim h
  | succ d =>
    obtain ⟨t,p⟩ := q
    rw [Pin] at h ⊢
    rcases h with ⟨m,e⟩|⟨A,m,e⟩
    · exact .inl ⟨m,fun x u => e x (sub x u)⟩
    exact .inr ⟨A,m,fun x u => e x (sub x u)⟩

theorem stable_tip (r : Tip L b c a x) : Stable (plan b c) (Quiet L b c) (Patch b c a) := by
  obtain ⟨_,_,m,_,i,j,_,_⟩ := r
  rintro y z p ⟨l,t⟩ ⟨k,w⟩ ⟨f,g⟩
  have v := agree t w p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u⟩ := t
  obtain ⟨_,_,_,_,_,_,q,_,_,h,_⟩ := w
  rw [u a m i j g (.inl f.2.1),← v]
  exact ⟨q,h⟩

theorem quiet_mark (p : Quiet L b c x) : Mark b c x := by
  obtain ⟨a,_,_,_,_,_,_,f,_⟩ := p
  exact f.1

theorem quiet_half (h : Double L) (b c : Box d) :
    2*census 1 1 (ind (Quiet L b c))≤2^d*adj b c := by
  rw [← amount,← ind_mark]
  apply Hawkowl.bound (plan b c) (fun _ v => quiet_mark v)
    (fun _ _ p v => (joint p (quiet_mark v)).1)
  rintro x ⟨a,t⟩
  have z := stable_tip t
  obtain ⟨u,v,w,e,f,g,l,_,_,o,_⟩ := t
  exact ⟨Patch b c a,⟨l,o⟩,subset_pin (pinned l (apart (Sandgrouse.partial_of_full h) u v w e f g)) (fun _ h => h.1),z⟩

end Ternary.Triller
