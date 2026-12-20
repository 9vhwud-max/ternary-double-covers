import Ternary.ActiveMass

/-! Local array estimates for odd-hit counts. -/
namespace Ternary.Active
open Lower Chart

def lineOK (g : Cut → Nat) : Prop := ∀ u, 2*g u ≤ sum4 g ∧ g u % 2 = 0

def surface (f : Cut → Cut → Nat) := sum4 (fun i => sum4 (f i))
def centre (f : Cut → Cut → Nat) := sum3 (fun i => sum3 (fun j => f (some i) (some j)))

private theorem full (f : Cut → Nat)
    (h : lineOK f) : sum4 f = 0 ∨ 4 ≤ sum4 f := by
  have := h none; have := h (some 0); have := h (some 1); have := h (some 2)
  simp only [sum4,sum3] at *
  omega

private theorem row (f : Cut → Nat) (h : ∀ i, f (some i) % 4 = 2) :
    6 ≤ sum4 f ∧ sum3 (fun i => f (some i)) % 4 = 2 := by
  have := h 0; have := h 1; have := h 2
  simp only [sum4,sum3]
  omega

theorem surface_min (f : Cut → Cut → Nat)
    (rows : ∀ i, lineOK (f i)) (cols : ∀ j, lineOK (fun i => f i j)) :
    surface f = 0 ∨ 8 ≤ surface f := by
  have hh : lineOK (fun i => sum4 (f i)) := by
    intro u
    have := cols none u
    have := cols (some 0) u
    have := cols (some 1) u
    have := cols (some 2) u
    simp only [sum4,sum3] at *
    omega
  have bound (u) : sum4 (f u) = 0 ∨ (8 ≤ surface f) := by
    have : 2 * sum4 (f u) ≤ surface f := (hh u).1
    have := full _ (rows u)
    omega
  have := bound none
  have := bound (some 0)
  have := bound (some 1)
  have := bound (some 2)
  simp only [surface,sum4,sum3] at *
  omega

theorem surface_ok (f : Cut → Cut → Nat)
    (rows : ∀ i, lineOK (f i)) (cols : ∀ j, lineOK (fun i => f i j))
    (h : ∀ i j, f (some i) (some j) % 4 = 2) (hd : surface f % 4 = 0) :
    24 ≤ surface f ∧ (surface f = 24 → centre f = 18) ∧ centre f % 4 = 2 := by
  have er := full _ (rows none)
  have ec := full _ (cols none)
  have c (i) := row _ (h i)
  have := c 0; have := c 1; have := c 2
  have ha : centre f ≤ surface f := by simp only [centre,surface,sum4,sum3]; omega
  have hl : centre f % 4 = 2 ∧ 18 ≤ centre f := by
    have hc (i j : Fin 3) : 2 ≤ f (some i) (some j) := by have := h i j; omega
    have he (i) : 6 ≤ sum3 (fun j => f (some i) (some j)) := by
      have := hc i 0; have := hc i 1; have := hc i 2; simp only [sum3]; omega
    have := he 0; have := he 1; have := he 2
    simp only [centre,sum3] at *
    omega
  have hb : centre f + 4 ≤ surface f := by
    have e : sum4 (f none) ≠ 0 ∨ sum4 (fun i => f i none) ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      have e₁ : sum4 (f none) = 0 := Classical.byContradiction (fun h => hn (.inl h))
      have e₂ : sum4 (fun i => f i none) = 0 := Classical.byContradiction (fun h => hn (.inr h))
      have eq : centre f = surface f := by
        simp only [surface,centre,sum4,sum3] at e₁ e₂ ⊢; omega
      omega
    simp only [surface,centre,sum4,sum3] at er ec e ⊢
    omega
  omega

def mass3 (f : Cut → Cut → Cut → Nat) := sum4 (fun i => surface (f i))
def core3 (f : Cut → Cut → Cut → Nat) := sum3 (fun i => centre (f (some i)))

def profile3 (a b c : Nat) : Prop :=
  (c=0 ∨ 8≤c) ∧ 72+c ≤ a ∧ (72+c=a → b=54) ∧ b%4=2

theorem make_profile (f : Cut → Cut → Cut → Nat)
    (s : surface (f none) = 0 ∨ 8 ≤ surface (f none))
    (h : ∀ i, 24 ≤ surface (f (some i)) ∧
      (surface (f (some i)) = 24 → centre (f (some i)) = 18) ∧
      centre (f (some i)) % 4 = 2) :
    profile3 (mass3 f) (core3 f) (surface (f none)) := by
  have := h 0; have := h 1; have := h 2
  simp only [profile3,mass3,core3,sum4,sum3]
  omega

private theorem bounds {a b x y z : Nat} (hx : profile3 a b x) (hy : profile3 a b y)
    (hz : profile3 a b z) (ha : a%8=0) (e : b ≤ a) (u : a ≤ b+x+y+z) :
    88 ≤ a := by
  unfold profile3 at *
  omega

theorem cube_min (f : Cut → Cut → Cut → Nat)
    (hx : profile3 (mass3 f) (core3 f) (surface (f none)))
    (hy : profile3 (mass3 (fun j i k => f i j k)) (core3 (fun j i k => f i j k))
      (surface (fun i k => f i none k)))
    (hz : profile3 (mass3 (fun k i j => f i j k)) (core3 (fun k i j => f i j k))
      (surface (fun i j => f i j none))) (ha : mass3 f % 8 = 0) :
    88 ≤ mass3 f := by
  have eqy : mass3 (fun j i k => f i j k) = mass3 f ∧
      core3 (fun j i k => f i j k) = core3 f := by
    simp only [mass3,core3,surface,centre,sum4,sum3]; constructor <;> ac_rfl
  have eqz : mass3 (fun k i j => f i j k) = mass3 f ∧
      core3 (fun k i j => f i j k) = core3 f := by
    simp only [mass3,core3,surface,centre,sum4,sum3]; constructor <;> ac_rfl
  rw [eqy.1,eqy.2] at hy
  rw [eqz.1,eqz.2] at hz
  apply bounds hx hy hz ha <;> simp only [mass3,core3,surface,centre,sum4,sum3] <;> omega

end Ternary.Active
