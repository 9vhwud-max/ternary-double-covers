import Ternary.FulmarGross

/-! Odd traces of the covered region lie on points and lines. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

theorem unit_marks (b : Box j) :
    census 1 1 (fun c => vol c b%2) = 2^j := by
  rw [odd_box,show 2*1=2 by decide,show 1+1=2 by decide,
    ←Nat.pow_add,Nat.add_sub_of_le (pairs_le b)]

theorem volume_pair {b : Box j} (h : AllPair b) (c : Window j) :
    vol c b = 0 ∨ vol c b = 2^stars c := by
  induction j with
  | zero => exact .inr rfl
  | succ j ih =>
    obtain ⟨s,b⟩ := b
    cases s with
    | one _ => contradiction
    | omitOne x =>
      rcases ih (b:=b) h c.2 with e|e
      · simp [vol,e]
      cases u : c.1 with
      | none =>
        have hv : overlap none (.omitOne x)=2 :=
          (by decide : ∀ y, overlap none (.omitOne y)=2) x
        right
        simp [vol,e,u,hv,stars,Nat.pow_succ,Nat.mul_comm]
      | some y =>
        by_cases a : y=x <;> simp [vol,e,u,stars,overlap,Side.hit,a]

theorem mass_inner (h : Twice L) (c : Window j) :
    2 * mass c (inner L) = total L (vol c) := by
  have e : (fun t => 2*inner L t) = tally L := by
    funext t
    have := h t
    unfold inner; omega
  rw [←mass_mul,e,mass_tally]

theorem off_lines (p : Pure L) (h : Twice L) (hk : 2 ≤ stars c) :
    CometCore.load L c = 0 := by
  have hd : (4:Nat) ∣ 2^stars c := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk
    rw [ha,Nat.pow_add]
    exact ⟨2^a,rfl⟩
  have ht (A : List (Box j)) (p : Pure A) : total A (vol c)%4=0 := by
    induction A with
    | nil => rfl
    | cons b B ih =>
      have hz := ih (fun u hu => p u (by simp [hu]))
      have he := volume_pair (p b (by simp)) c
      have := Nat.mod_eq_zero_of_dvd hd
      rw [total_cons]; omega
  have := ht L p
  have := mass_inner h c
  unfold CometCore.load
  omega

theorem point_marked (p : Pure L) (hk : stars c=0) :
    total L (vol c) = total L (fun b => vol c b%2) := by
  induction L with
  | nil => rfl
  | cons b B ih =>
    have he := volume_pair (p b (by simp)) c
    rw [hk,Nat.pow_zero] at he
    rw [total_cons,total_cons,ih (fun u hu => p u (by simp [hu]))]
    omega

end Ternary.Fulmar
