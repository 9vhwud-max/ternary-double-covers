import Ternary.ThornSupport
import Ternary.UmberRepair

/-! An arbitrary test of the five remaining pair indicators. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Price := Nat → Nat → Nat → Nat → Nat → Nat

def charge (g : Price) (x : Box 5) :=
  g (isPair x.1) (isPair x.2.1) (isPair x.2.2.1)
    (isPair x.2.2.2.1) (isPair x.2.2.2.2.1)

def flags : {d : Nat} → Box d → Word Bool d
  | 0, _ => ()
  | _+1, x => (decide (isPair x.1 = 1),flags x.2)

theorem one_price {d : Nat} (x : Box d) (g : Word Bool d → Nat) :
    maskSum d (fun v => Joint.atom x v * g v) = g (flags x) := by
  induction d with
  | zero => simp [maskSum,Joint.atom,flags]
  | succ d ih =>
    rw [maskSum]
    cases h : x.1
    · simpa [Joint.atom,h,matchBit,isPair,flags] using ih x.2 (fun v => g (false,v))
    · simpa [Joint.atom,h,matchBit,isPair,flags] using ih x.2 (fun v => g (true,v))

theorem raw_price {d : Nat} (L : List (Box d)) (g : Word Bool d → Nat) :
    total L (fun x => g (flags x)) = maskSum d (fun m => Joint.freq L m * g m) := by
  induction L with
  | nil => simp [Joint.freq]
  | cons x xs ih =>
    rw [total_cons, ih]
    simp only [Joint.freq, total_cons, Nat.add_mul, mask_add, one_price]

def bill (g : Price) (U : Grid) : Nat :=
  ((((((U.1.1.1.1.1 * g 0 0 0 0 0) + (U.2.1.1.1.1 * g 0 0 0 0 1)) +
  ((U.1.2.1.1.1 * g 0 0 0 1 0) + (U.2.2.1.1.1 * g 0 0 0 1 1))) +
  (((U.1.1.2.1.1 * g 0 0 1 0 0) + (U.2.1.2.1.1 * g 0 0 1 0 1)) +
  ((U.1.2.2.1.1 * g 0 0 1 1 0) + (U.2.2.2.1.1 * g 0 0 1 1 1)))) +
  ((((U.1.1.1.2.1 * g 0 1 0 0 0) + (U.2.1.1.2.1 * g 0 1 0 0 1)) +
  ((U.1.2.1.2.1 * g 0 1 0 1 0) + (U.2.2.1.2.1 * g 0 1 0 1 1))) +
  (((U.1.1.2.2.1 * g 0 1 1 0 0) + (U.2.1.2.2.1 * g 0 1 1 0 1)) +
  ((U.1.2.2.2.1 * g 0 1 1 1 0) + (U.2.2.2.2.1 * g 0 1 1 1 1))))) +
  (((((U.1.1.1.1.2 * g 1 0 0 0 0) + (U.2.1.1.1.2 * g 1 0 0 0 1)) +
  ((U.1.2.1.1.2 * g 1 0 0 1 0) + (U.2.2.1.1.2 * g 1 0 0 1 1))) +
  (((U.1.1.2.1.2 * g 1 0 1 0 0) + (U.2.1.2.1.2 * g 1 0 1 0 1)) +
  ((U.1.2.2.1.2 * g 1 0 1 1 0) + (U.2.2.2.1.2 * g 1 0 1 1 1)))) +
  ((((U.1.1.1.2.2 * g 1 1 0 0 0) + (U.2.1.1.2.2 * g 1 1 0 0 1)) +
  ((U.1.2.1.2.2 * g 1 1 0 1 0) + (U.2.2.1.2.2 * g 1 1 0 1 1))) +
  (((U.1.1.2.2.2 * g 1 1 1 0 0) + (U.2.1.2.2.2 * g 1 1 1 0 1)) +
  ((U.1.2.2.2.2 * g 1 1 1 1 0) + (U.2.2.2.2.2 * g 1 1 1 1 1))))))

def fare (g : Price) (v : Word Bool 5) :=
  g v.1.toNat v.2.1.toNat v.2.2.1.toNat v.2.2.2.1.toNat v.2.2.2.2.1.toNat

theorem price_eq (L : List (Box 5)) (g : Price) :
    total L (charge g) = bill g (grid L) := by
  have b (s : Side) : (decide (isPair s = 1)).toNat = isPair s := by
    cases s <;> rfl
  have hr : charge g = fun x => fare g (flags x) := by
    funext x
    simp only [charge,fare,flags,b]
  rw [hr,raw_price L (fare g)]
  rfl

/-- Charges on the seven possible supports in order (a,b,c,i,j). -/
def seven (g : Price) :=
  g 0 0 1 0 0 * 3 + g 1 1 0 0 0 * 4 + g 1 1 1 0 0 * 4 +
  g 0 0 0 1 1 * 12 + g 1 1 1 1 0 * 6 + g 1 1 1 0 1 * 6 +
  g 1 1 1 1 1 * 6

def shift0 (g : Price) : Price := fun c a b i j => g a b c i j

def shift1 (g : Price) : Price := fun a c b i j => g a b c i j

theorem bill0 (g : Price) : bill (shift0 g) (Thorn.form tip0) = seven g := by
  simp only [Support.P0,bill,shift0,seven,Thorn.form,tip0,arm,topCell,shape,Nat.zero_mul,
    Nat.zero_add,Nat.add_zero]
  omega

theorem bill1 (g : Price) : bill (shift1 g) (Thorn.form tip1) = seven g := by
  simp only [Support.P0,bill,shift1,seven,Thorn.form,tip1,arm,topCell,shape,Nat.zero_mul,
    Nat.zero_add,Nat.add_zero]
  omega

theorem bill2 (g : Price) : bill g (Thorn.form tip2) = seven g := by
  simp only [Support.P0,bill,seven,Thorn.form,tip2,arm,topCell,shape,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  omega

end Ternary.Violet
