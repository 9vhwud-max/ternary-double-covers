import Ternary.TorrentduckProducts

/-! No leakage from a packet would contradict its defining escape property. -/
namespace Ternary.Torrentduck
open Lower Chart
set_option maxHeartbeats 3730000
set_option maxRecDepth 4096

open scoped Classical
variable {α β : Type}
variable {V : List α} {W : List β}
variable {T : (α → Int) → α → Int} {G U : α → Prop}

def Sparse (f : α → Int) (G : α → Prop) := ∀ x, ¬G x → f x=0

noncomputable def mask (R : α → Prop) (f : α → Int) := fun x => if R x then f x else 0

def Orthogonal (V : List α) (T : (α → Int) → α → Int) :=
  ∀ f g, dot V f g=0 → dot V (T f) (T g)=0

def Packet (T : (α → Int) → α → Int) (G R : α → Prop) :=
  (∀ f, Sparse f G → ∀ y, G y → T (mask R f) y=mask R (T f) y) ∧
  (∀ f, Sparse f R → Sparse (T f) R → ∀ y, f y=0)

theorem confine (h : MapZ T) (a : ∀ x, x∈V) (o : Orthogonal V T)
    (b : Packet T G U) {f} (p : Sparse f G) (s : Sparse (T f) G) :
    ∀ y, mask U f y=0 := by
  let g := mask U f
  have z : dot V g (fun x => g x-f x)=0 := by
    apply dot_zero
    intro x
    unfold g mask
    split <;> simp
  have l : T (fun x => g x-f x)=fun y => T g y-T f y := by
    funext y
    simpa only [Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg] using h 1 (-1) g f y
  have m := o _ _ z
  rw [l] at m
  have r (x) : T g x=0 ∨ T g x=T f x ∨ T f x=0 := by
    by_cases v : G x
    · change T (mask U f) x=0 ∨ T (mask U f) x=T f x ∨ _
      rw [b.1 f p _ v,mask]
      split <;> simp
    exact .inr (.inr (s x v))
  refine b.2 g (fun x v => by simp [g,mask,v]) ?_
  intro x v
  by_cases y : G x
  · exact (b.1 f p _ y).trans (by simp [mask,v])
  exact vanished r m (a x) (s x y)

end Ternary.Torrentduck
