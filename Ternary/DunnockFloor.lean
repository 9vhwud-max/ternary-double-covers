import Ternary.DunnockBid

/-! A single bid is cheap to discard, including at a vacant centre. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
theorem thin_below (w a aa d h : Nat) (hw : 38321≤w) (hu : w≤396626)
    (ha : a≤2) (hd : d≤a) (hh : h≤1) (he : aa=bit a 2) :
    base+311450*h≤lightFee w a aa d h+474403 := by
  have ht := light_floor a aa d h ha hd hh he
  have e : h=0 ∨ h=1 := by omega
  rcases e with rfl|rfl <;> simp only [lightFee,Nat.mul_zero,Nat.mul_one] at ht ⊢ <;> omega

theorem thick_below (w b bb h z : Nat) (hw : w≤258940) (hb : b≤2)
    (hh : h≤1) (he : bb=bit b 2) :
    base+311450*h≤heavyFee w b bb h z+892918 := by
  have ht := heavy_floor b bb h z hb hh he
  have e : h=0 ∨ h=1 := by omega
  rcases e with rfl|rfl <;>
    simp only [heavyFee,Nat.mul_add,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.mul_comm w 3] at ht ⊢ <;>
    omega

theorem positive_bid {p h : Nat} (i j m z v : Nat) (hp : 0<p) (hh : h≤1) :
    base+19*p ≤ fee p i j h m z v+324926*p := by
  obtain ⟨a,b⟩ := slot_limit (i:=i) (j:=j) (m:=m)
  have cap (x : Nat) : bit x 3≤x%2 := by unfold bit; split <;> omega
  unfold Blackcap.fee positiveFee
  simp only [show p≠0 by omega,ite_false]
  split
  · have hu := thin_below (thin m i j) (i%2+j%2) (i%2*(j%2)) (bit i 3+bit j 3) h
      (by unfold thin; omega) a (by omega) (Nat.add_le_add (cap i) (cap j)) hh
      ((show ∀ i j : Fin 2, i.val*j.val=bit (i.val+j.val) 2 by decide)
        ⟨i%2,by omega⟩ ⟨j%2,by omega⟩)
    omega
  have hu := thick_below (if p=2 then thick m i j else 0) (2-(i%2+j%2)) ((1-i%2)*(1-j%2))
    h z (by split <;> omega) (by omega) hh
    ((show ∀ i j : Fin 2, (1-i.val)*(1-j.val)=bit (2-(i.val+j.val)) 2 by decide)
      ⟨i%2,by omega⟩ ⟨j%2,by omega⟩)
  omega

theorem vacant_bid (r s t e f g : Nat) (hr : r≤1) (hs : s≤1)
    (ht : t+e≤1) (hf : f≤r) (hg : g≤s) :
    base≤exactVacant r s t e f g+190200*(r+s) := by
  have h := vacant_rebate r s t e f g (r*s) ht hf hg (Nat.mul_le_mul hf hg)
  have u := Nat.mul_le_mul_left r hs
  have v := Nat.mul_le_mul_right s hr
  rw [Nat.mul_one] at u; rw [Nat.one_mul] at v
  unfold cheapVacant at h
  rw [Nat.mul_assoc 78750] at h
  omega

theorem at_bid (h : Cell L J v) (i j : Fin d) (hk : k∈J) :
    asking L v ≤ bid L v i j k+324926*halfAt L v+190200*(rim L v j+rim L v i) := by
  by_cases hp : halfAt L v=0
  · have hz : loadAt L v k%2=0 := by
      apply Classical.byContradiction; intro ne
      have he := endpoint_nonzero h.exactCover
        (i:=k) (v:=v) (by rw [h.parity hk]; omega)
      rw [twice h.exactCover] at he; omega
    have hu : base ≤ emptyBid L v i j k+190200*(bit (loadAt L v j) 2+bit (loadAt L v i) 2) :=
      vacant_bid _ _ _ _ _ _ (bit_cap ..) (bit_cap ..) (by unfold bit; repeat' first | split | omega)
        (aperture_small ..) (aperture_small ..)
    simpa [asking,bid,Blackcap.fee,hp,hz,rim,bit] using hu
  unfold asking bid
  exact Nat.le_trans (positive_bid _ _ _ _ _ (by omega) (by omega)) (Nat.le_add_right _ _)

end Ternary.Dunnock
