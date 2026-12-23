import Ternary.WrenScreen
import Ternary.SupportDefs

/-! All pair-support tables at size twelve in dimension three, modulo
the six permutations of coordinates. No side colours are quotiented here. -/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

open Support (P3 c30 c31 c32 c33)

def shape (a b c d e f g z : Nat) : P3 := (((a,b),(c,d)),((e,f),(g,z)))

def view (L : List (Box 3)) : P3 :=
  shape (C L 0) (Xi L 0) (Xi L 1) (Xij L 0 1) (Xi L 2) (Xij L 0 2) (Xij L 1 2) (C L 3)

def relabel : P3 → List P3
  | (((a,b),(c,d)),((e,f),(g,z))) =>
    [shape a b c d e f g z,
     shape a b e f c d g z,
     shape a c b d e g f z,
     shape a c e g b d f z,
     shape a e b f c g d z,
     shape a e c g b f d z]

def atlas : List P3 :=
  [shape 0 0 0 0 3 3 3 3,
   shape 0 0 0 3 3 0 3 3,
   shape 0 0 0 4 3 0 2 3,
   shape 0 0 0 4 3 1 1 3,
   shape 0 0 0 6 3 0 0 3,
   shape 0 0 2 0 3 3 0 4,
   shape 0 0 2 2 3 0 1 4,
   shape 0 0 2 3 3 0 0 4,
   shape 0 2 2 0 3 0 0 5,
   shape 2 0 0 0 0 3 4 3,
   shape 2 0 0 0 2 2 2 4,
   shape 2 0 0 4 2 0 0 4,
   shape 6 0 0 0 0 0 0 6]

def hits (u : P3) := (relabel u).any fun v => decide (v ∈ atlas)

def accepted : P3 → Bool
  | (((a,b),(c,d)),((e,f),(g,_))) =>
    test a b c d e f g &&
    test a b e f c d g &&
    test a c b d e g f &&
    test a c e g b d f &&
    test a e b f c g d &&
    test a e c g b f d

local instance : DecidableRel (fun u v : P3 => v ∉ relabel u) := fun u v =>
  inferInstanceAs (Decidable (¬v ∈ relabel u))

theorem different : atlas.length = 13 ∧ atlas.Pairwise (fun u v => v ∉ relabel u) := by
  decide +kernel

theorem accepted_view {L : List (Box 3)} (h : Double L) : accepted (view L) = true := by
  have main (i j k : Fin 3) (p : Frame i j k) := test_ok h p
  have t01 := Xij_symm L 1 0
  have t02 := Xij_symm L 2 0
  have t12 := Xij_symm L 2 1
  have h0 := main 0 1 2 (by unfold Frame; decide)
  have h1 := main 0 2 1 (by unfold Frame; decide)
  have h2 := main 1 0 2 (by unfold Frame; decide)
  have h3 := main 1 2 0 (by unfold Frame; decide)
  have h4 := main 2 0 1 (by unfold Frame; decide)
  have h5 := main 2 1 0 (by unfold Frame; decide)
  simp only [t01,t02,t12] at h1 h2 h3 h4 h5
  simp only [view,shape,accepted,h0,h1,h2,h3,h4,h5,Bool.and_true]

private theorem counts (L : List (Box 3)) :
    c31 (view L) = C L 1 ∧ c32 (view L) = C L 2 := by
  have t := sum_frame (i := 0) (j := 1) (k := 2) (by unfold Frame; decide)
  constructor
  · rw [← sum_Xi,t]; rfl
  · have s := sum_Xij L
    simp only [t, show ∀ i, Xij L i i = 0 by intro i; simp [Xij],
      Xij_symm L 1 0,Xij_symm L 2 0,Xij_symm L 2 1] at s
    change Xij L 0 1 + Xij L 0 2 + Xij L 1 2 = _
    omega

theorem sizes {L : List (Box 3)} (h : Double L) :
    let p := view L
    c30 p + c31 p + c32 p + c33 p = L.length ∧
      c30 p + 2*c31 p + 4*c32 p + 8*c33 p = 54 := by
  dsimp only
  rw [(counts L).1,(counts L).2]
  change C L 0 + C L 1 + C L 2 + C L 3 = _ ∧
    C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3 = _
  rw [show (54 : Nat) = total L (fun x => 2^pairs x) from (volume h).symm,
    show L.length = total L (fun _ => 1) by rw [total_const,Nat.one_mul]]
  unfold C
  simp only [← total_scale, ← total_plus]
  constructor <;> apply congrArg (total L) <;> funext x <;>
    have hr := pairs_le x <;>
    have e : pairs x = 0 ∨ pairs x = 1 ∨ pairs x = 2 ∨ pairs x = 3 := by omega
  all_goals rcases e with e|e|e|e <;> rw [e] <;> decide

def upto (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && upto f n

theorem upto_use {f : Nat → Bool} {n v : Nat} (h : upto f n = true) (le : v ≤ n) :
    f v = true := by
  induction n with
  | zero => rw [show v = 0 by omega]; exact h
  | succ n ih =>
    simp only [upto, Bool.and_eq_true] at h
    by_cases e : v = n+1
    · rw [e]; exact h.1
    exact ih h.2 (by omega)

def sweep (a r s z : Nat) (goal : P3 → Bool) :=
  upto (fun b => upto (fun c =>
    upto (fun d => upto (fun f =>
      let p := shape a b c d (r-b-c) f (s-d-f) z
      !accepted p || goal p) (s-d)) s) (r-b)) r

theorem sweep_use (goal : P3 → Bool) (u : P3) (h : accepted u = true)
    (run : sweep (c30 u) (c31 u) (c32 u) (c33 u) goal = true) : goal u = true := by
  obtain ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,g,z⟩ := u
  change Nat at a b c d e f g z
  simp only [sweep, c30,c31,c32,c33] at run
  have hb := upto_use run (show b ≤ b+c+e by omega)
  have hc := upto_use hb (show c ≤ b+c+e-b by omega)
  have hd := upto_use hc (show d ≤ d+f+g by omega)
  have hf := upto_use hd (show f ≤ d+f+g-d by omega)
  simpa only [show b+c+e-b-c=e by omega, show d+f+g-d-f=g by omega, shape, h,
    Bool.not_true,Bool.false_or] using hf

private def band (a b c z : Nat) : Prop :=
  (a=0 ∧ b=1 ∧ c=9 ∧ z=2) ∨
  (a=0 ∧ b=3 ∧ c=6 ∧ z=3) ∨
  (a=0 ∧ b=5 ∧ c=3 ∧ z=4) ∨
  (a=0 ∧ b=7 ∧ c=0 ∧ z=5) ∨
  (a=2 ∧ b=0 ∧ c=7 ∧ z=3) ∨
  (a=2 ∧ b=2 ∧ c=4 ∧ z=4) ∨
  (a=2 ∧ b=4 ∧ c=1 ∧ z=5) ∨
  (a=4 ∧ b=1 ∧ c=2 ∧ z=5) ∨
  (a=6 ∧ b=0 ∧ c=0 ∧ z=6)

private theorem interval {a b c z : Nat} (n : a+b+c+z=12) (v : a+2*b+4*c+8*z=54) :
    band a b c z := by
  have ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;> simp [band] <;> omega

set_option maxHeartbeats 12000000 in
private theorem result {a b c z : Nat} (h : band a b c z) : sweep a b c z hits = true := by
  unfold band at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ <;>
    decide +kernel

theorem twelve_upper {L : List (Box 3)} (h : Double L) (size : L.length = 12) :
    hits (view L) = true := by
  have u := sizes h
  rw [size] at u
  exact sweep_use hits _ (accepted_view h) (result (interval u.1 u.2))

end Ternary.Wren
