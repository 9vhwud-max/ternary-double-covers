import Ternary.OakMatch

/-! The high-rank entry is unrestricted; only the second rank needs a bound to order the table. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem local_order (B : P4) (sz : c42 B ≤ 22)
    (h0 : potential B ≤ potential (swap0 B))
    (h1 : potential B ≤ potential (swap1 B))
    (h2 : potential B ≤ potential (swap2 B)) : ordered B = true := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists B
  change normal i j k l p q r s t u = true
  unfold normal
  apply decide_eq_true
  simp only [potential,swap0,swap1,swap2,form] at h0 h1 h2
  simp only [c42,form] at sz
  lia

theorem orderedEnough (goal : P4 → Prop)
    (large : ∀ x, 22 < c42 x → goal x)
    (sorted : ∀ L, Modular L → ordered (table L) = true → goal (table L))
    (sw0 : ∀ x, goal (swap0 x) → goal x)
    (sw1 : ∀ x, goal (swap1 x) → goal x)
    (sw2 : ∀ x, goal (swap2 x) → goal x) :
    ∀ L, Modular L → goal (table L) := by
  intro L
  suffices ∀ n : Nat, ∀ A, potential (table A) = n → Modular A → goal (table A) from
    this _ L rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A eq h
    by_cases high : 22 < c42 (table A)
    · exact large _ high
    by_cases h0 : potential (table A) ≤ potential (swap0 (table A))
    case neg =>
      obtain ⟨B,c,_,q⟩ := realize0 h
      apply sw0
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl c
    by_cases h1 : potential (table A) ≤ potential (swap1 (table A))
    case neg =>
      obtain ⟨B,c,_,q⟩ := realize1 h
      apply sw1
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl c
    by_cases h2 : potential (table A) ≤ potential (swap2 (table A))
    case neg =>
      obtain ⟨B,c,_,q⟩ := realize2 h
      apply sw2
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl c
    exact sorted A h (local_order _ (Nat.le_of_not_lt high) h0 h1 h2)

def offers (a b c t : Nat) : Prop :=
    1302 ≤ 127*a+126*b+96*c+36*t ∧
    2742 ≤ 277*a+270*b+204*c+72*t ∧ 240 ≤ 25*a+24*b+18*c+6*t

instance (a b c t : Nat) : Decidable (offers a b c t) := by unfold offers; infer_instance

def strip (a b : Nat) :=
  upto (fun c => upto (fun t =>
    if 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t ∧ ¬offers a b c t then
      look a b c t
    else true) 39) 13

theorem from_strip {a b c t z : Nat} (h : limits a b c t z) (loss : ¬offers a b c t)
    (s : strip a b = true) : look a b c t = true := by
  obtain ⟨_,_,_,p,q⟩ := h
  have box : ∀ (w x y v : Nat), ¬offers w x y v → y ≤ 13 ∧ v ≤ 39 := by
    clear p q s loss
    intro w x y v short
    unfold offers at short
    omega
  obtain ⟨r,e⟩ := box _ _ _ _ loss
  unfold strip at s
  have top := upto_use (v:=c) (n:=13) s r
  have u := upto_use (v:=t) (n:=39) top e
  rw [ite_eq_left (show 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t ∧ ¬offers a b c t
    from ⟨p,q,loss⟩)] at u
  exact u

end Ternary.Oak
