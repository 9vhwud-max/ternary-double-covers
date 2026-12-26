import Ternary.OwletColour

/-! The odd vertices of every square have opposite correlations. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem secondary (h : Covers L) (r : Point d) (e : i ≠ j) {t : Test d}
    (b : norm t) (u v : Bool) :
    let g := fun a => hue r i a * hue r j a
    arraySum L g (col r (col r t j v) i u) +
    arraySum L g (col r (col r t j v) i (!u)) +
    (arraySum L g (col r (col r t j (!v)) i u) +
     arraySum L g (col r (col r t j (!v)) i (!u))) = 0 := by
  dsimp only
  rw [shift_hue,shift_hue]
  have c (x) := first h r j (replace_norm b i (axis r i + x)) v
  have c₁ := c 1
  have c₂ := c 2
  unfold col at c₁ c₂
  unfold seen col
  simp only [put_swap _ j i _ _ e.symm]
  omega

theorem col_at (r : Point d) (m : Word Bool d) (i : Fin d) :
    col r (tests r m) i (axis m i) = tests r m ∧
    col r (tests r m) i (!axis m i) = tests r (other m i) := by
  unfold col other
  rw [← tests_put,put_mask,tests_put r m i (!axis m i)]
  exact ⟨rfl,rfl⟩

theorem hue_off {g : Item d → Int} (z : g (tip r) = 0) (L : List (Item d))
    (m : Word Bool d) :
    arraySum (tip r :: L) g (tests r m) = freq L r m g := by
  rw [arraySum,zsum_cons,z,Int.zero_mul,Int.zero_add]
  rfl

theorem balance_one (h : Punctured L r) (m : Word Bool d) (i : Fin d) :
    freq L r m (hue r i) = 0 := by
  have c := first h.full r i (tests_norm r m) (axis m i)
  rw [(col_at r m i).1,(col_at r m i).2,hue_off (hue_dot _ _),hue_off (hue_dot _ _)] at c
  by_cases e : pop m % 2 = 0
  · exact even_freq h e _
  have f : pop (other m i) % 2 = 0 := by have := parity m i;omega
  rw [even_freq h f,Int.add_zero] at c
  exact c

def cross (r : Point d) (i j : Fin d) (a : Item d) := hue r i a * hue r j a

theorem balance_two (h : Punctured L r) (e : i ≠ j) (q : pop m % 2 = 1) :
    freq L r m (cross r i j) + freq L r (other (other m i) j) (cross r i j) = 0 := by
  have c := secondary h.full r e (tests_norm r m) (axis m i) (axis m j)
  have z : cross r i j (tip r) = 0 := by rw [cross,hue_dot,Int.zero_mul]
  have f (k) : pop (other m k) % 2 = 0 := by have := parity m k;omega
  dsimp only at c
  rw [(col_at r m j).1,(col_at r m j).2,(col_at r m i).1,(col_at r m i).2] at c
  have a := col_at r (other m j) i
  rw [away_bit _ e.symm] at a
  rw [a.1,a.2,swap_bits m j i] at c
  change arraySum _ (cross r i j) _ + arraySum _ (cross r i j) _ +
    (arraySum _ (cross r i j) _ + arraySum _ (cross r i j) _) = 0 at c
  simp only [hue_off z,even_freq h (f i),even_freq h (f j),Int.add_zero,Int.zero_add] at c
  exact c

end Ternary.Owlet
