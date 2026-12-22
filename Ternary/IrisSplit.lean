import Ternary.IrisSpike

/-! Splitting preserves the cover and cannot reduce the full mark energy. -/
namespace Ternary.Iris
open Lower Chart SupportCode Active BeaconCut
set_option maxHeartbeats 2400000
variable {d : Nat}

private theorem splitSide (s : Side) (p : 0 < isPair s) :
    ∃ a b : Side, ∀ v, s.hit v = a.hit v+b.hit v := by
  cases s with
  | one _ => simp [isPair] at p
  | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by revert j;decide) with rfl|rfl|rfl
    · exact ⟨.one 1,.one 2,by decide⟩
    · exact ⟨.one 0,.one 2,by decide⟩
    · exact ⟨.one 0,.one 1,by decide⟩

theorem splitBox (b : Box d) (p : 0 < pairs b) :
    ∃ u v : Box d, (∀ y, hit b y = hit u y+hit v y) ∧
      ∀ x, vol x b = vol x u + vol x v := by
  induction d with
  | zero => simp [pairs] at p
  | succ d ih =>
    rcases Nat.eq_zero_or_pos (isPair b.1) with q|q
    · have l : 0 < pairs b.2 := by
        rw [pairs] at p;cases h : b.1 <;> simp [h,isPair] at p q <;> omega
      obtain ⟨u,v,a,c⟩ := ih b.2 l
      refine ⟨(b.1,u),(b.1,v),?_,?_⟩
      · intro y;change b.1.hit y.1 * hit b.2 y.2 = b.1.hit y.1 * hit u y.2+b.1.hit y.1 * hit v y.2
        rw [a,Nat.mul_add]
      intro x
      change overlap x.1 b.1*vol x.2 b.2 = overlap x.1 b.1*vol x.2 u+overlap x.1 b.1*vol x.2 v
      rw [c,Nat.mul_add]
    obtain ⟨u,v,a⟩ := splitSide _ q
    have c (z : Cut) : overlap z b.1 = overlap z u + overlap z v := by
      cases z with
      | some j => exact a j
      | none => simp only [overlap,a];omega
    refine ⟨(u,b.2),(v,b.2),?_,?_⟩
    · intro y;change b.1.hit y.1 * hit b.2 y.2 = u.hit y.1*hit b.2 y.2+v.hit y.1*hit b.2 y.2
      rw [a,Nat.add_mul]
    intro x
    change overlap x.1 b.1*vol x.2 b.2 = overlap x.1 u*vol x.2 b.2+overlap x.1 v*vol x.2 b.2
    rw [c,Nat.add_mul]

private theorem splitList (L : List (Box d)) (h : L.length < total L (vol (top d))) :
    ∃ K : List (Box d), K.length = L.length+1 ∧ (∀ y, tally K y = tally L y) ∧
       ∀ x, count L x ≤ count K x := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rcases Nat.eq_zero_or_pos (pairs b) with p|p
    · rw [List.length_cons,total_cons,top_vol,p,Nat.pow_zero] at h
      obtain ⟨K,m,a,c⟩ := ih (by omega)
      refine ⟨b::K,by simp [m],?_,?_⟩
      · intro y;change hit b y+tally K y = hit b y+tally L y
        rw [a]
      intro x;exact Nat.add_le_add_left (c x) (oddHit x b)
    obtain ⟨u,v,a,c⟩ := splitBox _ p
    refine ⟨u::v::L,rfl,?_,?_⟩
    · intro y;change hit u y+(hit v y+tally L y)=hit b y+tally L y
      rw [a,Nat.add_assoc]
    intro x;simp only [count,total_cons,oddHit,c];omega

theorem pad {L : List (Box d)} (h : Double L) {n : Nat} (lo : L.length ≤ n) (hi : n ≤ 2*3^d) :
    ∃ K : List (Box d), Double K ∧ K.length = n ∧ energy L ≤ energy K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction k with
  | zero => exact ⟨L,h,rfl,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨P,p,m,f⟩ := ih (by omega)
    have e (j : Nat) : mass (top j) (fun _ => 2) = 2*3^j := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [top,mass,ih,Nat.pow_succ];omega
    have t : total P (vol (top d)) = 2*3^d := by
      rw [←mass_tally,funext p,e]
    obtain ⟨K,l,a,c⟩ := splitList P (by omega)
    exact ⟨K,fun y => (a y).trans (p y),by omega,Nat.le_trans f
      (census_mono 1 1 (fun x => Nat.mul_le_mul (c x) (c x)))⟩

theorem minusOne {L : List (Box d)} (h : Double L) (cheap : L.length < 2^d) :
    ∃ K : List (Box d), Double K ∧ K.length+1 = 2^d ∧ energy L ≤ energy K := by
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  obtain ⟨K,p,m,g⟩ := pad h (n:=2^d-1) (by omega) (by omega)
  exact ⟨K,p,by omega,g⟩

end Ternary.Iris
