import Ternary.JadeDist

/-! Canonicalize the pair letters about a mask, and flip the first
conflicting singleton. Both operations preserve the conflict set. -/
namespace Ternary.KiteFar
open Lower Chart SupportCode Beacon IrisDist JadeDist
open Active.Refine.Foot.Offset.Carrier (dist)
set_option maxHeartbeats 2500000
variable {d : Nat} {b c a : Box d}

def canon : {d : Nat} → Box d → Box d → Box d
  | 0, _, _ => ()
  | _+1, b, c => (if pairBit b.1 then b.1 else c.1, canon b.2 c.2)

private def other (i j : Fin 3) : Fin 3 :=
  if i.val+j.val=1 then 2 else if i.val+j.val=2 then 1 else 0

private def turn (s t : Side) : Side :=
  match s,t with
  | .one i,.one j => .one (other i j)
  | _,_ => t

def spin : {d : Nat} → Box d → Box d → Box d
  | 0, _, _ => ()
  | _+1, b, c => if clash b.1 c.1 then (turn b.1 c.1,c.2) else (c.1,spin b.2 c.2)

private theorem change (s t : Side) (m : clash s t = true) :
    turn s t ≠ t ∧ clash s (turn s t) = true ∧ turn s (turn s t) = t ∧
    overlapSize s (turn s t) = overlapSize s t ∧ 0 < overlapSize t (turn s t) ∧
    pairBit s = false ∧ pairBit (turn s t) = false := by
  revert m
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j => revert i j;decide

theorem spinLaw (b c : Box d) :
    spin b (spin b c) = c ∧ profile b (spin b c) = profile b c ∧
      jointSize b (spin b c) = jointSize b c := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨e,f,u⟩ := ih b.2 c.2
    by_cases h : clash b.1 c.1 = true
    · obtain ⟨_,x,y,z,_⟩ := change _ _ h
      simp [spin,h,x,y,profile,together]
      refine ⟨rfl,rfl,?_⟩
      exact (together b (turn b.1 c.1,c.2)).trans (congrArg (· * jointSize b.2 c.2) z)
    simp [spin,h,e,f,profile,together]
    refine ⟨rfl,rfl,?_⟩
    exact (together b (c.1,spin b.2 c.2)).trans (congrArg (overlapSize b.1 c.1 * ·) u)

private theorem two (s : Side) : overlapSize s s = 2 := by
  cases s with | one i | omitOne i => revert i;decide

theorem selfPrice (b : Box d) : jointSize b b = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [together,two,ih,Nat.pow_succ,Nat.mul_comm]

def Aligned (b c : Box d) := support b = support c ∧ canon b c = c

theorem supp {b c : Box (d+1)} :
    support b = support c ↔ pairBit b.1 = pairBit c.1 ∧ support b.2 = support c.2 :=
  @Prod.mk.injEq Bool (Mask d) _ _ _ _ |> Iff.of_eq

theorem layers {b c : Box (d+1)} : Aligned b c ↔
    (pairBit b.1 = pairBit c.1 ∧ (pairBit b.1 = true → b.1=c.1)) ∧ Aligned b.2 c.2 := by
  unfold Aligned
  rw [supp,canon]
  have q (u : Side) (v : Box d) : (u,v) = c ↔ u=c.1 ∧ v=c.2 := Iff.of_eq (@Prod.mk.injEq Side (Box d) u v c.1 c.2)
  rw (config := { transparency := .default }) [q]
  split <;> grind

private theorem side (s t : Side) (u : pairBit s = pairBit t)
    (v : pairBit s = true → s=t) (h : clash s t ≠ true) : s=t := by
  revert u v h
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j => revert i j;decide

theorem flipEdge (h : Aligned b c) (n : b ≠ c) :
    Aligned b (spin b c) ∧ Edge c (spin b c) := by
  induction d with
  | zero => exact False.elim (n rfl)
  | succ d ih =>
    obtain ⟨⟨u,v⟩,w⟩ := layers.mp h
    by_cases z : clash b.1 c.1 = true
    · obtain ⟨y,_,_,_,p,q,r⟩ := change _ _ z
      simp [spin,z]
      refine ⟨layers.mpr ⟨⟨q.trans r.symm,by simp [q]⟩,w⟩,?_,?_⟩
      · change (if c.1=turn b.1 c.1 then 0 else 1)+dist c.2 c.2 = 1
        rw [ite_eq_right (Ne.symm y),self]
      rw (config := { transparency := .default }) [together]
      exact Nat.mul_pos p (show 0 < jointSize c.2 c.2 by rw [selfPrice];exact Nat.two_pow_pos _)
    have e := side _ _ u v z
    have f : b.2 ≠ c.2 := fun g => n (Prod.ext e g)
    obtain ⟨k,j,l⟩ := ih w f
    simp [spin,z]
    refine ⟨layers.mpr ⟨⟨u,v⟩,k⟩,?_,?_⟩
    · change (if c.1=c.1 then 0 else 1)+dist c.2 (spin b.2 c.2) = 1
      rw [ite_eq_left rfl,j]
    rw (config := { transparency := .default }) [together]
    exact Nat.mul_pos (show 0 < overlapSize c.1 c.1 by rw [two];decide) l

theorem normalize (h : support b = support c) :
    Aligned b (canon b c) ∧ profile b (canon b c) = profile b c ∧
    jointSize b c ≤ jointSize b (canon b c) ∧
    (canon b c ≠ c → 2*jointSize b c ≤ jointSize b (canon b c)) := by
  induction d with
  | zero => exact ⟨⟨rfl,rfl⟩,rfl,Nat.le_refl _,fun z => False.elim (z rfl)⟩
  | succ d ih =>
    rw [supp] at h
    obtain ⟨u,v,x,y⟩ := ih h.2
    rw [layers,profile,profile,together,together,canon]
    by_cases p : pairBit b.1 = true
    · have a (t : Side) : clash b.1 t = false := by
        revert p;cases b.1 <;> simp [clash,pairBit]
      simp only [p,ite_true,a,u,v,two,implies_true,true_and]
      refine ⟨rfl,?_⟩
      by_cases q : b.1=c.1
      · rw [←q,two]
        exact ⟨Nat.mul_le_mul_left _ x,fun n => Nat.mul_le_mul_left _ (y (fun l => n (Prod.ext q l)))⟩
      have e (s t : Side) (z : s≠t) : overlapSize s t ≤ 1 := by
        revert z;cases s with
        | one i | omitOne i =>
          cases t with
          | one j | omitOne j => revert i j;decide
      have := Nat.mul_le_mul (e _ _ q) x
      omega
    have pe : pairBit c.1=false := h.1.symm.trans (by simpa using p)
    simp [p,pe,u,v]
    refine ⟨rfl,Nat.mul_le_mul_left _ x,?_⟩
    intro n
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (y (fun l => n (Prod.ext rfl l)))

end Ternary.KiteFar
