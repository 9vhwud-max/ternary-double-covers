import Ternary.OpalGap

/-! A symmetric matching between any two minimum partitions.
Each occurrence of either partition has a unique mate on the other side,
and mating boxes have a common point. The identity is linear, and applies
more generally to any list with constant mark count. -/
namespace Ternary.Peak
open Lower Chart DawnMix Active SupportCode
set_option maxHeartbeats 2300000
variable {d : Nat} {U : List (Box d)}

def partner : Side → Side → Nat
  | .one i, s => s.hit i
  | .omitOne i, s => 1-s.hit i

def mate : {n : Nat} → Box n → Box n → Nat
  | 0, _, _ => 1
  | _+1, a, b => partner a.1 b.1 * mate a.2 b.2

theorem symm (b c : Box d) : mate b c = mate c b := by
  have symmetric (s t : Side) : partner s t = partner t s := by
    cases s with | one v | omitOne v =>
      cases t with | one w | omitOne w => revert v w;decide
  induction d with
  | zero => rfl
  | succ n ih => rw [mate,mate,symmetric,ih]

theorem meet {b c : Box d} (h : mate b c ≠ 0) : ∃ x, hit b x=1 ∧ hit c x=1 := by
  have same (s t : Side) : partner s t ≠ 0 → ∃ v, s.hit v=1 ∧ t.hit v=1 := by
    cases s with | one v | omitOne v =>
      cases t with | one w | omitOne w => revert v w;decide
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ n ih =>
    rw [mate] at h
    obtain ⟨v,e,f⟩ := same b.1 c.1 (fun u => h (by rw [u,Nat.zero_mul]))
    obtain ⟨p,k,l⟩ := ih (b:=b.2) (c:=c.2) (fun u => h (by rw [u,Nat.mul_zero]))
    exact ⟨(v,p),by simp [hit,e,k],by simp [hit,f,l]⟩

private theorem split (z : Cut) (x : Window d) (b : Box (d+1)) :
    oddHit (d:=d+1) (z,x) b = (overlap z b.1%2)*oddHit x b.2 := by
  unfold oddHit
  change (overlap z b.1 * vol x b.2)%2=_
  rw [Nat.mul_mod]
  rcases overlap_cases z b.1 with e|e|e <;> rw [e] <;> omega

/-- Replacing the probe on a single axis by the dual of a side preserves
a constant sum. The four rows sum to twice the all-ones row. -/
private theorem reflect {α : Type} (L : List α) (s : α → Side) (f : α → Nat)
    (k : Nat) (p : ∀ z, total L (fun b => (overlap z (s b)%2)*f b)=k) (t : Side) :
    total L (fun b => partner t (s b)*f b) = k := by
  have row (a : Side) :
      overlap none a%2+overlap (some 0) a%2+overlap (some 1) a%2+overlap (some 2) a%2=2 := by
    cases a with | one v | omitOne v => revert v;decide
  have atV (v : Fin 3) : total L (fun b => (s b).hit v*f b) = k := by
    have z (a : Side) : a.hit v = overlap (some v) a%2 := by
      cases a with | one w | omitOne w => revert v w;decide
    simp only [z]
    exact p (some v)
  cases t with
  | one v => exact atV v
  | omitOne v =>
    have e : 2*total L f=k+k+k+k := by
      have a := p none;have b := p (some 0);have c := p (some 1);have u := p (some 2)
      have plus {x y z w : Nat} (l : x=y) (r : z=w) : x+z=y+w := by omega
      have w := plus (plus (plus a b) c) u
      simp only [←total_plus,←Nat.add_mul,row,total_scale] at w
      exact w
    have j (a : Side) : partner (.omitOne v) a + a.hit v = 1 := by
      cases a with | one w | omitOne w => revert v w;decide
    have u : total L (fun b => partner (.omitOne v) (s b)*f b)+
        total L (fun b => (s b).hit v*f b) = total L f := by
      simp only [←total_plus,←Nat.add_mul,j,Nat.one_mul]
    rw [atV] at u
    omega

theorem dual {α : Type} (L : List α) (k : Nat) (a : Box d)
    (b : α → Box d) (f : α → Nat)
    (p : ∀ x, total L (fun u => f u * oddHit x (b u)) = k) :
    total L (fun u => f u * mate a (b u)) = k := by
  induction d generalizing f with
  | zero => exact p ()
  | succ n ih =>
    have g (z : Cut) : total L
        (fun u => (overlap z (b u).1%2) * (f u * mate a.2 (b u).2)) = k := by
      simp only [←Nat.mul_assoc]
      apply ih a.2 (fun u => (b u).2)
      intro x
      specialize p (z,x)
      simp only [split,Nat.mul_assoc,Nat.mul_left_comm (f _) (overlap z _%2)] at p ⊢
      exact p
    have r := reflect L (fun u => (b u).1) (fun u => f u * mate a.2 (b u).2) k g a.1
    simp only [mate,Nat.mul_left_comm (f _) (partner _ _)]
    exact r

theorem regular (k : Nat) (p : ∀ x, count U x=k) (b : Box d) :
    total U (mate b) = k := by
  simpa only [id_eq,Nat.one_mul] using dual U k b id (fun _ => 1) (by
    intro x;simpa [count] using p x)

private theorem entry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨z,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    cases z with
    | none => omega
    | some j =>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

/-- At minimum size every window has exactly one mark. -/
theorem marks (p : ∀ t, tally U t=1) (s : U.length=2^d) (x : Window d) :
    count U x=1 := by
  have h : Mixed [] U := by intro t;rw [p];rfl
  have u := Kite.joint h
  have e : CometCore.weight ([] : List (Box d)) = 0 := by
    unfold CometCore.weight
    rw [show CometCore.bit ([] : List (Box d)) = (fun _ => 0) by funext x;simp [CometCore.bit],census_const]
    simp
  rw [e,s,Kite.book] at u
  have q := entry (fun y => Kite.shared U y * count U y) x
  have t := Kite.parity h x
  rw [show CometCore.bit [] x=0 by simp [CometCore.bit]] at t
  unfold Kite.shared at q u
  split at q <;> simp only [Nat.one_mul,Nat.zero_mul] at q <;> omega

theorem matching (p : ∀ t, tally U t=1) (s : U.length=2^d) (b : Box d) :
    total U (mate b)=1 := regular 1 (marks p s) b

end Ternary.Peak
