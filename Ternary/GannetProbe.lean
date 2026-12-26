import Ternary.Root
import Ternary.DawnMix

/-! Integer tensor contractions with unit total. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

abbrev Test (d : Nat) := Word (Fin 3 → Int) d

def norm : {d : Nat} → Test d → Prop
  | 0, _ => True
  | _+1, t => t.1 0 + t.1 1 + t.1 2 = 1 ∧ norm t.2

def act (f : Fin 3 → Int) (s : Side) :=
  f 0 * (s.hit 0 : Int) + f 1 * (s.hit 1 : Int) + f 2 * (s.hit 2 : Int)

def score : {d : Nat} → Test d → Box d → Int
  | 0, _, _ => 1
  | _+1, t, b => act t.1 b.1 * score t.2 b.2

def testSum : {d : Nat} → Test d → (Point d → Int) → Int
  | 0, _, f => f ()
  | _+1, t, f => t.1 0 * testSum t.2 (fun x => f (0,x)) +
      t.1 1 * testSum t.2 (fun x => f (1,x)) +
      t.1 2 * testSum t.2 (fun x => f (2,x))

theorem test_const {t : Test d} (h : norm t) (k : Int) :
    testSum t (fun _ => k) = k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨he,ht⟩ := h
    simp only [testSum,ih ht]
    rw [←Int.add_mul,←Int.add_mul,he,Int.one_mul]

theorem test_linear (t : Test d) (a : Int) (f g : Point d → Int) :
    testSum t (fun x => a*f x+g x) = a*testSum t f+testSum t g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [testSum,ih]; grind

theorem test_box {t : Test d} (h : norm t) (b : Box d) :
    testSum t (fun x => hit b x) = score t b := by
  induction d with
  | zero => simp [testSum,hit,score]
  | succ d ih =>
    have he (a : Fin 3) :
        testSum t.2 (fun x => (b.1.hit a : Int) * hit b.2 x) =
          b.1.hit a * score t.2 b.2 := by
      simpa only [Int.add_zero,test_const h.2,ih h.2] using
        test_linear t.2 (b.1.hit a) (fun x => hit b.2 x) (fun _ => 0)
    simp only [testSum,hit,Int.natCast_mul,he,score,act]
    grind

end Ternary.Gannet
