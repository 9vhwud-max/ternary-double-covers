import Ternary.OrioleGrid

/-! Two ternary Latin squares in normalized coordinates. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

def Bij (f : Z → Z) := (∀ x y, f x = f y → x = y) ∧ ∀ v, ∃ w, f w = v
def Latin (f : Z → Z → Z) :=
  (∀ x a b, f x a = f x b → a = b) ∧ ∀ y a b, f a y = f b y → a = b

def rename (f : Z → Z → Z) (s : Z) : Z :=
  if s = f 0 0 then 0 else if s = f 0 1 then 1 else 2

def plane (f : Z → Z → Z) (x y : Z) : Z := rename f (f x y)

variable {f g : Z → Z → Z}

theorem Latin.bij (h : Latin f) : Bij (rename f) :=
  nice _ _ (fun e => (by decide : (0:Z) ≠ 1) (h.1 0 0 1 e))

theorem Latin.relabel (h : Latin f) : Latin (plane f) :=
  ⟨fun x a b e => h.1 x a b (h.bij.1 _ _ e),fun y a b e => h.2 y a b (h.bij.1 _ _ e)⟩

theorem Latin.fixed (h : Latin f) (y : Z) : plane f 0 y = y := by
  have a : f 0 1 ≠ f 0 0 := fun e => (by decide : (1:Z) ≠ 0) (h.1 _ _ _ e)
  have b : f 0 2 ≠ f 0 0 := fun e => (by decide : (2:Z) ≠ 0) (h.1 _ _ _ e)
  have c : f 0 2 ≠ f 0 1 := fun e => (by decide : (2:Z) ≠ 1) (h.1 _ _ _ e)
  rcases (show y=0 ∨ y=1 ∨ y=2 by revert y;decide) with rfl|rfl|rfl <;> simp [plane,rename,a,b,c]

theorem Latin.shift (h : Latin f) (x y : Z) : plane f x y = y + plane f x 0 := by
  by_cases e : x=0
  · subst x;rw [h.fixed,h.fixed];revert y;decide
  have n (y) : plane f x y ≠ y :=
    fun w => e (h.relabel.2 y x 0 (w.trans (h.fixed y).symm))
  have w : ∀ a b c : Z, a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 1 → c ≠ 2 →
      a=0+a ∧ b=1+a ∧ c=2+a := by decide +kernel
  have v := w _ _ _ (fun z => (by decide : (0:Z) ≠ 1) (h.relabel.1 x 0 1 z))
    (fun z => (by decide : (0:Z) ≠ 2) (h.relabel.1 x 0 2 z))
    (fun z => (by decide : (1:Z) ≠ 2) (h.relabel.1 x 1 2 z)) (n 0) (n 1) (n 2)
  rcases (show y=0 ∨ y=1 ∨ y=2 by revert y;decide) with rfl|rfl|rfl
  · exact v.1
  · exact v.2.1
  · exact v.2.2

theorem full_three {v : Z → Z} (h : ∀ x y, v x = v y → x = y) : Bij v := by
  have a : v 0 ≠ v 1 := fun z => (by decide : (0:Z) ≠ 1) (h _ _ z)
  have b : v 0 ≠ v 2 := fun z => (by decide : (0:Z) ≠ 2) (h _ _ z)
  have c : v 1 ≠ v 2 := fun z => (by decide : (1:Z) ≠ 2) (h _ _ z)
  refine ⟨h,fun t => ?_⟩
  rcases exhaust a b c t with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem negative (h : Latin f) (l : Latin g)
    (o : ∀ x y t, f x y = f 0 t → g x y = g 0 t → x=0) (x : Z) :
    plane g x 0 = -plane f x 0 := by
  by_cases e : x = 0
  · subst x;rw [h.fixed,l.fixed];rfl
  have a : plane f x 0 ≠ 0 := fun w => e (h.relabel.2 0 x 0 (w.trans (h.fixed 0).symm))
  have b : plane g x 0 ≠ 0 := fun w => e (l.relabel.2 0 x 0 (w.trans (l.fixed 0).symm))
  have c : plane f x 0 ≠ plane g x 0 := by
    intro z
    exact e (o x 0 (plane f x 0) (h.bij.1 _ _ (h.fixed _).symm)
      (l.bij.1 _ _ (z.symm.trans (l.fixed _).symm)))
  exact (show ∀ u v : Z, u ≠ 0 → v ≠ 0 → u ≠ v → v = -u by decide +kernel) _ _ a b c

end Ternary.Oriole
