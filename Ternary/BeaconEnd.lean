import Ternary.BeaconUniform
import Ternary.BeaconMask

namespace Ternary.Beacon
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Aurora AuroraPay
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {A : Bands d} {b : Box d}

/-- All gold directions are in the *same* band and require a pair
side of every marking box, not merely of a chosen representative. -/
theorem span (g : Gold L i x) (m : b ∈ L) (e : oddHit x b = 1) :
    Front.rich L x ≤ widthOn (component L i) b := by
  apply sumI_mono
  intro j
  by_cases f : Gold L j x
  case neg => simp [f]
  have c : component L i j = 1 := ite_eq_left
    (Active.Refine.linked (step_gold g).1 (step_gold f).1)
  have t : isPair (axis b j) = 1 :=
    Carrier.side (step_gold f).2 (carried (u:=axis x j) m (by rw [put_back,e]))
  simp [c,f,t]

theorem charged (h : Double L) (w : Five L) (q : Covers L A) (p : debit L x ≠ 0) :
    exempt A L x = 0 := by
  have a := dominance h w x
  unfold Surge.bright at a
  split at a
  case isFalse => omega
  rename_i z
  obtain ⟨n,_,i,g,c⟩ := z
  have k : 3 ≤ Front.rich L x := by
    unfold AuroraPay.debit at p
    split at p
    · rename_i v;have e := v.2;unfold Full at e;omega
    split at p
    · rename_i v
      have e := full4 v.2 v.1
      unfold Full at e;omega
    contradiction
  have o : Aurora.hits (component L i) x = 0 := by
    have e (j) : (if axis x j = none then component L i j else 0) = 0 := by
      by_cases ne : i=j
      · subst j
        have s : axis x i ≠ none := by
          intro l;have t := (step_gold g).2;rw [←l,put_back] at t;omega
        simp [s]
      by_cases l : component L i j = 1
      · simp [c j ne l]
      have v : component L i j ≤ 1 := by unfold component;split <;> decide
      simp [show component L i j = 0 by omega]
    simp [Aurora.hits,e,sumI_zero]
  have u : exempt A L x ≤ total L (fun _ => 0) := by
    apply total_le
    intro b m
    by_cases e : oddHit x b = 1
    · have z := lit (q.2 i x g) (Nat.le_trans k (span g m e)) o
      simp [z]
    have z : oddHit x b = 0 := by unfold oddHit at *;omega
    simp [z]
  simpa [total_const] using u

theorem refund (h : Double L) (w : Five L) (q : Covers L A) (x : Window d) :
    debit L x + 6*exempt A L x ≤ 6*count L x := by
  by_cases e : debit L x = 0
  · rw [e,Nat.zero_add];exact Nat.mul_le_mul_left _ (capExempt L A x)
  rw [charged h w q e]
  have := premium h w x;omega

theorem boxPrice (h : Double L) (w : Five L) (q : Covers L A) :
    10*census 1 1 (Junction.bill L) + 120*census 1 1 (dark L) +
      30*census 1 1 (residue L) + 60*census 1 1 (Junction.large L) +
      6*census 1 1 (exempt A L) ≤ 36*(2^d*L.length) := by
  have p := census_mono 1 1 (refund h w q)
  simp only [census_add,census_mul,census_count] at p
  have := onlyEnds h w
  omega

theorem ledger (h : Double L) (w : Five L) (q : Covers L A) :
    720*4^d + 16*census 1 1 (single L) + 1320*census 1 1 (dark L) +
      480*census 1 1 (residue L) + 120*census 1 1 (Junction.large L) +
      5*(Surge.profit L + 112*census 1 1 (free L) + 48*census 1 1 (Junction.high L) +
        4*census 1 1 (Junction.spare L) + 4*census 1 1 (PrismLow.slack L)) +
      12*census 1 1 (exempt A L) ≤ 792*(2^d*L.length) := by
  have := boxPrice h w q
  have := Surge.surplus h w
  omega

end Ternary.Beacon
