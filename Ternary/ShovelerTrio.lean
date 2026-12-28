import Ternary.DovekieMain

/-! One shared exterior probe and one shared suffix test. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
/-- A pair colour visible at the probe and at a single common suffix test. -/
def See (b : Box (d+2)) (y : Cut) (w : Window d) (i : Fin 3) :=
  b.2.1=.omitOne i ∧ mark (d:=d+1) (y,w) (b.1,b.2.2)≠0

def Joint (B : List (Box (d+2))) :=
  ∀ y w, (∀ i, ∃ b∈B, See b y w i) →
    ∀ v, ∃ i, v≠i ∧ ∀ b∈B, See b y w i → AllPair b.2.2

theorem joint_sub {C : List (Box (d+2))} (p : Joint B) (s : ∀ b∈C, b∈B) :
    Joint C := by
  intro y w h v
  have r (i) : ∃ b∈B, See b y w i := by
    obtain ⟨b,hb,q⟩ := h i
    exact ⟨b,s b hb,q⟩
  obtain ⟨i,l,a⟩ := p y w r v
  exact ⟨i,l,fun b hb => a b (s b hb)⟩

theorem seen_factor {b : Box (d+2)} {i : Fin 3} (m : See b y w i) :
    shows y b.1=1 ∧ mark w b.2.2≠0 := by
  have e : (overlap y b.1*vol w b.2.2)%2≠0 := m.2
  rw [Nat.mul_mod] at e
  constructor
  · unfold shows
    by_cases j : overlap y b.1%2=0
    · simp [j] at e
    omega
  · unfold mark
    intro t
    simp [t] at e

theorem see_all (p : Joint B)
    (f : ∀ v, ¬ Quiet (turn B) (y,w) v) : common B y ∧ Fulmar.stars w=0 := by
  have m (i) : ∃ b∈B, See b y w i := by
    obtain ⟨c,q⟩ := Classical.not_forall.mp (f i)
    obtain ⟨hc,g⟩ := Classical.not_forall.mp q
    obtain ⟨r,n⟩ := Classical.not_forall.mp g
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact ⟨b,hb,r,n⟩
  have l (v : Fin 3) : lit (branch (some v) B) y ∧ Fulmar.stars w=0 := by
    obtain ⟨i,ne,a⟩ := p y w m v
    obtain ⟨b,bh,h⟩ := m i
    obtain ⟨g,z⟩ := seen_factor h
    have t := a b bh h
    refine ⟨⟨(b.1,b.2.2),take_member bh _ ?_,t,g⟩,?_⟩
    · rw [Goldcrest.at_letter,h.1]; simp [Side.hit,ne]
    by_cases x : 0<Fulmar.stars w
    · exact (z (pure_zero t x)).elim
    omega
  exact ⟨fun v => (l v).1,(l 0).2⟩

end Ternary.Shoveler
