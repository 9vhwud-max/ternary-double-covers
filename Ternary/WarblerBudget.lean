import Ternary.WarblerPrice

/-! One simultaneous budget for the three tests. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def Fits (L : List (Item d)) (r : Point d) :=
  ∀ a ∈ L, matchesAt r a.1 = 0 → Qualified L r a

theorem receipt_bound (q : Twice L) (v : Fits L r) (ha : a ∈ L) :
    2^d * (units a * volume r a.1) ≤
      2^d * (2 * base r a) + funded L r a := by
  by_cases h : matchesAt r a.1 = 0
  · have y := v _ ha h
    simp only [Tropicbird.volume,base,ite_eq_left h,Nat.mul_one,funded]
    rcases y with y|⟨p,e⟩
    · unfold Paid at y
      rcases units_range a with p|p
      · rw [p,Nat.one_mul,Nat.one_mul]
        rw [p] at y
        exact ordinary_budget q ha h y
      · rw [p] at y
        rw [p,Nat.mul_left_comm _ 2]
        have z := mask_budget q ha h p y
        omega
    · rw [p,Nat.one_mul,Nat.one_mul]
      rcases e with f|f
      · exact aggregate_payment q ha h p f
      · exact tilted_payment q ha h p f
  · simp [Tropicbird.volume,h]

/-- Rows may independently use any of the three bounds. -/
theorem global_bound (q : Twice L) (v : Fits L r) :
    2^d + total L (highCount r) ≤ L.length := by
  have m := total_le L _ _ (fun _ ha => receipt_bound q v ha)
  rw [total_scale,total_plus,total_scale,total_scale] at m
  have z := binary_total q r
  unfold Tropicbird.weighted at z
  rw [z] at m
  have y := Nat.le_trans m (Nat.add_le_add_left (funding q r) _)
  rw [← Nat.mul_add] at y
  have := Nat.le_of_mul_le_mul_left y (show 0 < 2^d from Nat.pow_pos (by decide))
  have := partition L r
  omega

theorem mixed_budget {S M : List (Box d)} (q : DawnMix.Mixed S M)
    (h : Fits (tag S M) r) :
    2^d + total (tag S M) (highCount r) ≤ S.length+M.length := by
  rw [← tag_len]
  exact global_bound (tagged S M q) h

theorem ordinary_strict {B : List (Box d)} (q : Double B)
    (h : Fits (tag B []) r) : 2^d < B.length := by
  by_cases m : ∀ b ∈ B, matchesAt r b ≤ 1
  · exact Root.root_strict q r m
  have e : 0 < total (tag B []) (highCount r) := by
    by_cases e : 0 < total (tag B []) (highCount r)
    · exact e
    apply False.elim
    apply m
    intro b hb
    have x : (b,false) ∈ tag B [] := by simp [tag,hb]
    have u := member_le x (highCount r)
    change (if 2 ≤ matchesAt r b then 1 else 0) ≤ _ at u
    split at u <;> omega
  have v := global_bound (ordinary B q) h
  rw [tag_len,List.length_nil] at v
  omega

end Ternary.Warbler
