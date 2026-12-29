import Ternary.TrumpeterBill

/-! An edge and one surviving link suffice to preserve a triangle pin. -/
namespace Ternary.Gyrfalcon
open Lower Chart
set_option maxHeartbeats 3940000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Remnant (a b p : Box d) (x : Window d) : Prop :=
  Mark a b x ∧ (Mark a p x ∨ Mark b p x)

theorem lock {s t l : Side} {u : Cut} (e : ¬Meet s t l)
    (a : On s t u) (b : On s l u ∨ On t l u) : u=none := by
  cases u with
  | none => rfl
  | some i =>
    have f (p q : Side) (h : On p q (some i)) : p.hit i≠0 ∧ q.hit i≠0 := by
      unfold On Forktail.weight cell at h
      exact ⟨fun z => by simp [z] at h,fun z => by simp [z] at h⟩
    have := f s t a
    exact False.elim (e ⟨i,this.1,this.2,
      b.elim (fun h => (f _ _ h).2) (fun h => (f _ _ h).2)⟩)

theorem pin_link (w : Facet a b p x) (t : ¬Triple a b p)
    {G : Window d → Prop} (m : ∀ y, G y → Remnant a b p y) :
    Pin (plan a b) G := by
  induction d with
  | zero => exact False.elim (t ⟨(),Nat.one_ne_zero,Nat.one_ne_zero,Nat.one_ne_zero⟩)
  | succ d ih =>
    obtain ⟨s,a⟩ := a
    obtain ⟨r,b⟩ := b
    obtain ⟨l,p⟩ := p
    obtain ⟨u,x⟩ := x
    simp only [Facet,Forktail.mark] at w
    rw [plan,Pin]
    by_cases h : Meet s r l
    · have f : Facet a b p x := ⟨w.1.2,w.2.1.2,w.2.2.2⟩
      refine .inr ⟨Remnant a b p,ih f (fun k => t (tail h k)) (fun _ z => z),?_⟩
      rintro ⟨v,y⟩ j
      have z := m _ j
      simp only [Remnant,Forktail.mark] at z
      exact ⟨z.1.2,z.2.imp And.right And.right⟩
    have v := (block h w.1.1 w.2.1.1 w.2.2.1).2
    refine .inl ⟨?_,?_⟩
    · cases z : mode s r with
      | none => contradiction
      | some i => exact ⟨i,rfl⟩
    rintro ⟨v,y⟩ j
    have z := m _ j
    simp only [Remnant,Forktail.mark] at z
    exact lock h z.1.1 (z.2.imp And.left And.left)

end Ternary.Gyrfalcon
