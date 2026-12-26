import Ternary.RazorbillTwins

/-! Subsets and cuts of a bow-free tournament. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- Absence of two directed triangles meeting in one vertex, on part of the table. -/
def Safe (T : α → α → Bool) (P : α → Prop) : Prop :=
  ∀ ⦃a b c d e⦄, P a → P b → P c → P d → P e → Bow T a b c d e → False

theorem Safe.restrict {P Q : α → Prop} (s : Safe T P)
    (h : ∀ i, Q i → P i) : Safe T Q :=
  fun _ _ _ _ _ a b c d e => s (h _ a) (h _ b) (h _ c) (h _ d) (h _ e)

structure Round (T : α → α → Bool) (J : Mask α) (a b c : α) : Prop extends Tri T a b c where
  left : J a = true
  mid : J b = true
  right : J c = true

theorem Round.turn (r : Round T J a b c) : Round T J b c a :=
  ⟨r.toTri.turn,r.mid,r.right,r.left⟩

theorem apart (h : Tournament T) (e : T i j = true) : i ≠ j := by
  rintro rfl; simp [h.diag] at e

theorem flip (h : Tournament T) (ne : i ≠ j) (t : T i j = false) :
    T j i = true := by rw [h.skew (Ne.symm ne),t]; rfl

structure Good (D : Base α) (T : α → α → Bool) (J : Mask α) : Prop where
  table : Tournament T
  kept : keep D T J = true
  safe : Safe T (fun i => J i = true)

/-- Any nonempty dominating class of a retained set is the whole set. -/
theorem whole (h : Tournament T) (k : keep D T J = true) (P : α → Prop)
    (m : J a = true) (p : P a)
    (f : ∀ i j, J i = true → J j = true → P i → ¬ P j → T i j = true) :
    ∀ j, J j = true → P j := by
  let A := fun i => J i && decide (P i)
  let B := fun i => J i && !decide (P i)
  have g : Split J A B := by
    constructor
    · intro i
      unfold A B
      cases J i <;> cases decide (P i) <;> rfl
    · intro i
      unfold A B
      cases J i <;> cases decide (P i) <;> simp
  have v : Beats T A B := by
    intro i j hi hj
    simp [A,B] at hi hj
    exact f i j hi.1 hj.1 hi.2 hj.2
  intro j hj
  rcases h.no_cut k g v with e|e
  · have q := congrFun e a
    simp [A,empty,m,p] at q
  · have q := congrFun e j
    simpa [B,empty,hj] using q

end Ternary.Spoonbill
