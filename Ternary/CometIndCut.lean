import Ternary.CometIndJoint

namespace Ternary.CometInd
open Active Active.Refine Lower Chart SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {x : Window d} {b c : Box d}

/-- An arbitrary (even window-dependent) two-colouring. -/
def charge (p : Box d → Nat) (L : List (Box d)) (x : Window d) :=
  total L (fun b => p b * oddHit x b)

def repair (p : Box d → Nat) (x : Window d) (b c : Box d) :=
  if p b = p c then lit x b c else 0

noncomputable def cost (L : List (Box d)) (p : Box d → Nat) :=
  duos L fun b c => if p b = p c then adj b c else 0

private theorem weighted (L : List (Box d)) (p : Box d → Nat) (x : Window d) :
    total L (fun b => p b * total L (lit x b)) = charge p L x +
      duos L (fun b c => (p b+p c)*lit x b c) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have k (c) : p c * total (b::L) (lit x c) =
        p c * lit x b c + p c * total L (lit x c) := by
      rw [total_cons,Nat.mul_add,litSwap]
    have e : total L (fun c => (p b+p c)*lit x b c) =
        p b * total L (lit x b) + total L (fun c => p c * lit x b c) := by
      simp only [Nat.add_mul,total_plus,total_scale]
    rw [total_cons,funext k,total_plus,ih,total_cons,Nat.mul_add,duos,e]
    have s : lit x b b = oddHit x b := by rw [lit,loop];rfl
    rw [s];unfold charge;rw [total_cons]
    omega

private theorem diff (L : List (Box d)) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1)
    (x : Window d) :
    duos L (fun b c => (p b+p c)*lit x b c) + duos L (repair p x) =
      duos L (lit x) + 2*duos L (fun b c => (p b*p c)*lit x b c) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e (c) : (p b+p c)*lit x b c + repair p x b c =
        lit x b c + 2*((p b*p c)*lit x b c) := by
      have := bit b;have := bit c
      rcases (show p b=0 ∨ p b=1 by omega) with u|u <;>
        rcases (show p c=0 ∨ p c=1 by omega) with v|v <;>
        simp [repair,u,v] <;> omega
    have t := congrArg (total L) (funext e)
    rw [total_plus,total_plus,total_scale] at t
    simp only [duos]
    omega

/-- Complementary parity of selected vertices and uncut marks. -/
theorem cutParity (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) (x : Window d) :
    charge p L x % 2 + duos L (repair p x) % 2 = 1 := by
  have a := weighted L p x
  have u := totalMod L (fun b => p b * total L (lit x b))
  have z (b) : p b * total L (lit x b) % 2 = 0 := by
    rw [Nat.mul_mod,rowParity h,Nat.mul_zero]
  rw [funext z,total_const,Nat.zero_mul,a] at u
  have := diff L p bit x
  have := oddGraph h x
  omega

theorem adaptive (h : Double L) (p : Window d → Box d → Nat) (bit : ∀ x b, p x b ≤ 1) :
    4^d ≤ census 1 1 (fun x => charge (p x) L x % 2) +
      census 1 1 (fun x => duos L (repair (p x) x)) := by
  have pt (x : Window d) : 1 ≤ charge (p x) L x % 2 + duos L (repair (p x) x) := by
    have := cutParity h (p x) (bit x) x;omega
  have v := census_mono 1 1 pt
  rw [census_const,census_add,Nat.one_mul] at v
  exact v

theorem repaired (L : List (Box d)) (p : Box d → Nat) :
    census 1 1 (fun x => duos L (repair p x)) = 2^d*cost L p := by
  have t (b c : Box d) : census 1 1 (fun x => repair p x b c) =
      2^d*(if p b = p c then adj b c else 0) := by
    by_cases e : p b = p c
    · simpa only [repair,ite_eq_left e] using amount b c
    simp [repair,e,census_const]
  rw [allPairs]
  simp only [t,scale,cost]

theorem compressed (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) :
    4^d ≤ census 1 1 (fun x => charge p L x % 2) + 2^d*cost L p := by
  rw [←repaired]
  exact adaptive h (fun _ => p) (fun _ => bit)

theorem vertexCut (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) :
    2^d ≤ total L p + cost L p := by
  have v := compressed h p bit
  have e : census 1 1 (fun x => charge p L x % 2) ≤ census 1 1 (charge p L) :=
    census_mono 1 1 (fun _ => Nat.mod_le _ _)
  unfold charge at e v
  rw [census_total 1 1 L (fun x b => p b * oddHit x b)] at e
  simp only [census_mul,odd_count,Nat.mul_comm _ (2^d),total_scale] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,Nat.mul_add,show 2*2=4 by rfl];omega

theorem twoSides (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1) :
    2*2^d ≤ L.length + 2*cost L p := by
  let q := fun b => 1-p b
  have k := vertexCut h q (by intro b;unfold q;omega)
  have a := vertexCut h p bit
  have v : total L q + total L p = L.length := by
    have e (b) : q b+p b = 1 := by have := bit b;unfold q;omega
    rw [←total_plus,funext e,total_const,Nat.one_mul]
  have t : cost L q = cost L p := by
    unfold cost;apply congrArg (duos L);funext b c
    have e : q b = q c ↔ p b = p c := by
      have := bit b;have := bit c;unfold q;omega
    simp only [e]
  omega

theorem sparseRepair (h : Double L) (p : Box d → Nat) (bit : ∀ b, p b ≤ 1)
    (cheap : 2*cost L p ≤ L.length) : 2^d ≤ L.length := by
  have := twoSides h p bit;omega

end Ternary.CometInd
