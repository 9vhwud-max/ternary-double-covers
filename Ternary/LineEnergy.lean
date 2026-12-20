import Ternary.Dispatch

/-!
# A local upper bound on the energy of a weighted dispatch

The interacting axes at a hole can be split with arbitrary line weights.
The estimate charges contacts with other lines, not all members of an SCC.
-/
namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box d)}

private theorem twice_le (a b : Nat) : 2*a*b ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h|h <;> obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h <;>
    rw [hc] <;> grind

private theorem sqWeight (a b : Fin d → Nat) :
    sumI (fun i => a i * b i) ^ 2 ≤ sumI a * sumI (fun i => a i * b i ^ 2) := by
  let u i := a i * b i
  let v i := a i * b i ^ 2
  have r (i j) : 2*u i*u j ≤ v i*a j + a i*v j := by
    have := Nat.mul_le_mul_left (a i * a j) (twice_le (b i) (b j))
    unfold u v
    grind
  have e (i) : 2*u i*sumI u ≤ v i*sumI a + a i*sumI v := by
    have := sumI_mono (r i)
    rw [sumI_add,sumI_mul,sumI_mul,sumI_mul] at this
    exact this
  have g := sumI_mono fun i => show (2*sumI u)*u i ≤ sumI a*v i + sumI v*a i by
    rw [Nat.mul_right_comm,Nat.mul_comm (sumI a),Nat.mul_comm (sumI v)]
    exact e i
  rw [sumI_add,sumI_mul,sumI_mul,sumI_mul,Nat.mul_comm (sumI v),
    Nat.mul_assoc,← Nat.pow_two] at g
  change sumI u ^ 2 ≤ sumI a * sumI v
  omega

theorem line_swap (i : Fin d) (f g : Window d → Nat) :
    census 1 1 (fun c => f c * allAt i g c) =
    census 1 1 (fun c => g c * allAt i f c) := by
  have aux (a b : Window d → Nat) (c : Window d) :
      allAt i (fun z => a z * allAt i b z) c = allAt i a c * allAt i b c := by
    simp only [allAt,sum4,sum3,put_twice,Nat.add_mul]
  have e : allAt i (fun c => f c * allAt i g c) =
      allAt i (fun c => g c * allAt i f c) := by
    funext c; rw [aux,aux,Nat.mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
  rw [← average i,← average i,e]

private theorem only_zero (h : Double L) (i : Fin d) (c : Window d)
    (ho : field L i c % 2 = 1) (g : Window d → Nat)
    (hg : ∀ v, count L v ≠ 0 → g v = 0) :
    allAt i g c ^ 2 = allAt i (fun v => g v ^ 2) c := by
  have u := odd_unique h i c ho
  have k (v) : emptyAt L (put c i v) = 0 → g (put c i v) = 0 := by
    intro e; apply hg; intro hx; simp [emptyAt,hx] at e
  have a := k none; have b := k (some 0); have e := k (some 1); have f := k (some 2)
  simp only [allAt,sum4,sum3] at u ⊢
  by_cases ha : g (put c i none) = 0
  · by_cases hb : g (put c i (some 0)) = 0
    · by_cases he : g (put c i (some 1)) = 0
      · simp [ha,hb,he]
      · rw [f (by omega)]; simp [ha,hb]
    · rw [e (by omega),f (by omega)]; simp [ha]
  · rw [b (by omega),e (by omega),f (by omega)]; simp

/-- Weights are constant on a line; a line with positive weight must
have odd projection parity. Every hole has positive total weight. -/
structure Prices (L : List (Box d)) where
  fee : Fin d → Window d → Nat
  same : ∀ i c u, fee i (put c i u) = fee i c
  odd : ∀ i c, fee i c ≠ 0 → field L i c % 2 = 1
  live : ∀ c, count L c = 0 → 0 < sumI (fun i => fee i c)

namespace Prices

variable (p : Prices L)

def mass (c : Window d) := sumI (fun i => p.fee i c)
def contacts (c : Window d) := sumI (fun i => p.fee i c * allAt i p.mass c)

private theorem common (f : Window d → Nat) :
    ∃ D, 0 < D ∧ ∀ c, 0 < f c → f c ∣ D := by
  induction d with
  | zero =>
    by_cases e : f () = 0
    · exact ⟨1,by decide,by intro c; cases c; simp [e]⟩
    exact ⟨f (),by omega,by intro c; cases c; simp⟩
  | succ d ih =>
    obtain ⟨a,ha,ea⟩ := ih (fun c => f (none,c))
    obtain ⟨b,hb,eb⟩ := ih (fun c => f (some 0,c))
    obtain ⟨g,hg,eg⟩ := ih (fun c => f (some 1,c))
    obtain ⟨k,hk,ek⟩ := ih (fun c => f (some 2,c))
    refine ⟨a*b*(g*k),Nat.mul_pos (Nat.mul_pos ha hb) (Nat.mul_pos hg hk),?_⟩
    intro c he
    obtain ⟨u,c⟩ := c
    cases u with
    | none => exact Nat.dvd_trans (ea c he) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    | some i =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact Nat.dvd_trans (eb c he) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
      · exact Nat.dvd_trans (eg c he) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
      · exact Nat.dvd_trans (ek c he) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _))

private theorem swap (f : Window d → Nat) :
    census 1 1 (fun c => p.mass c * sumI (fun i => p.fee i c * allAt i f c)) =
      census 1 1 (fun c => f c * p.contacts c) := by
  have e (i : Fin d) :
      census 1 1 (fun c => p.mass c * (p.fee i c * allAt i f c)) =
      census 1 1 (fun c => f c * (p.fee i c * allAt i p.mass c)) := by
    have h := line_swap i (fun c => p.fee i c * p.mass c) f
    have m (c : Window d) : allAt i (fun z => p.fee i z * p.mass z) c =
        p.fee i c * allAt i p.mass c := by simp only [allAt,sum4,sum3,p.same,Nat.mul_add]
    simp only [m,Nat.mul_assoc,Nat.mul_left_comm (p.fee i _) (p.mass _)] at h
    exact h
  have := congrArg sumI (funext e)
  rw [← census_sumI 1 1 (fun i c => p.mass c * (p.fee i c * allAt i f c)),
      ← census_sumI 1 1 (fun i c => f c * (p.fee i c * allAt i p.mass c))] at this
  simpa only [contacts,sumI_mul] using this

theorem energy_bound (h : Double L) :
    ∃ (D : Nat) (w : Dispatch L D) (x : Window d → Nat),
      0 < D ∧ (∀ c, x c * p.mass c = D * emptyAt L c) ∧
      (∀ c, count L c ≠ 0 → x c = 0) ∧
      w.energy + D^2 * holes L ≤ census 1 1 (fun c => x c ^ 2 * p.contacts c) := by
  obtain ⟨D,hd,hdv⟩ := common p.mass
  let x c := if count L c = 0 then D / p.mass c else 0
  have ex (c) : x c * p.mass c = D * emptyAt L c := by
    by_cases hz : count L c = 0
    · simp [x,emptyAt,hz,Nat.div_mul_cancel (hdv c (p.live c hz))]
    simp [x,hz,emptyAt]
  have nx (c) (he : count L c ≠ 0) : x c = 0 := by simp [x,he]
  let w : Dispatch L D :=
    ⟨fun i c => x c * p.fee i c, fun c => by rw [sumI_mul]; exact ex c,
      fun i c he => p.odd i c (fun e => he (by rw [e,Nat.mul_zero]))⟩
  refine ⟨D,w,x,hd,ex,nx,?_⟩
  have each (c : Window d) : w.load c ^ 2 + D^2 * emptyAt L c ≤
      p.mass c * sumI (fun i => p.fee i c * allAt i (fun v => x v ^ 2) c) := by
    have e (i : Fin d) : p.fee i c * allAt i x c ^ 2 =
        p.fee i c * allAt i (fun v => x v ^ 2) c := by
      by_cases hz : p.fee i c = 0
      · simp [hz]
      rw [only_zero h i c (p.odd i c hz) x nx]
    have he := sqWeight (fun i => p.fee i c) (fun i => allAt i x c)
    simp only [e] at he
    apply Nat.le_trans _ he
    have eq (i) : allAt i (w.send i) c = p.fee i c * allAt i x c := by
      simp only [w,allAt,sum4,sum3,p.same,Nat.add_mul,Nat.mul_comm (p.fee i c)]
    by_cases hz : count L c = 0
    · have aux (i) : p.fee i c * allAt i x c = x c * p.fee i c := by
        rw [←eq]; exact w.along h i c hz
      simp only [Dispatch.load,hz,ite_true,emptyAt,aux,sumI_mul,Nat.zero_pow (by decide : 0<2),
        Nat.zero_add,Nat.mul_one]
      have hq := ex c
      simp only [mass,emptyAt,hz,ite_true,Nat.mul_one] at hq
      rw [hq]; exact Nat.le_refl _
    simp only [Dispatch.load,hz,ite_false,emptyAt,Nat.mul_zero,Nat.add_zero,eq]
    exact Nat.le_refl _
  have s := census_mono 1 1 each
  rw [census_add,census_mul,p.swap (fun v => x v ^ 2)] at s
  exact s

/-- A variable local cap is enough; it is its *mean over holes* that
is compared to 10. The common denominator b is arbitrary. -/
theorem cap (h : Double L) {b : Nat} (U : Window d → Nat)
    (hu : ∀ c, count L c = 0 → b*p.contacts c ≤ U c * p.mass c ^ 2) :
    ∃ (D : Nat) (w : Dispatch L D), 0 < D ∧
      b*w.energy + b*D^2*holes L ≤ D^2*census 1 1 U := by
  obtain ⟨D,w,x,hd,ex,nx,s⟩ := p.energy_bound h
  refine ⟨D,w,hd,?_⟩
  have e (c) : b*(x c ^ 2 * p.contacts c) ≤ D^2 * U c := by
    by_cases hz : count L c = 0
    · have ee := ex c
      simp only [emptyAt,hz,ite_true,Nat.mul_one] at ee
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (hu c hz))
      rw [Nat.mul_left_comm,← Nat.mul_pow,ee,Nat.mul_comm]
      exact Nat.le_refl _
    simp [nx c hz]
  have t := census_mono 1 1 e
  rw [census_mul,census_mul] at t
  rw [Nat.mul_assoc b,← Nat.mul_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ s) t

theorem threshold (h : Double L) {b : Nat} (hb : 0 < b) (U : Window d → Nat)
    (hu : ∀ c, count L c = 0 → b*p.contacts c ≤ U c * p.mass c ^ 2)
    (budget : census 1 1 U ≤ 10*b*holes L) : 2^d ≤ L.length := by
  obtain ⟨D,w,hd,s⟩ := p.cap h U hu
  apply w.threshold h hd
  have e := Nat.le_trans s (Nat.mul_le_mul_left _ budget)
  apply Nat.le_of_mul_le_mul_left _ hb
  grind

theorem local_test (h : Double L)
    (hu : ∀ c, count L c = 0 → p.contacts c ≤ 10 * p.mass c ^ 2) : 2^d ≤ L.length := by
  apply p.threshold h (b:=1) (by decide) (fun c => 10 * emptyAt L c)
  · intro c e
    simpa only [emptyAt,e,ite_true,Nat.one_mul,Nat.mul_one] using hu c e
  rw [census_mul,Nat.mul_one]
  exact Nat.le_refl _

theorem crowded (h : Double L) (hs : L.length < 2^d) (p : Prices L) :
    ∃ c, count L c = 0 ∧ 10 * p.mass c ^ 2 < p.contacts c := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_lt hs (p.local_test h fun c z => Nat.le_of_not_lt fun e => no ⟨c,z,e⟩)

end Prices
end Ternary.Active
