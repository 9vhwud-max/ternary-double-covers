import Ternary.ActiveRank
import Ternary.ProbeProduct

/-!
# A second-moment test for intersections of chosen lines

At each empty window split M units arbitrarily among the odd lines.
Each share is sent to all three other positions of its line.
-/
namespace Ternary.Active
open Lower Chart
variable {d M : Nat} {L : List (Box d)}

def emptyAt (L : List (Box d)) (c : Window d) := if count L c = 0 then 1 else 0
def occupied (L : List (Box d)) (c : Window d) := if count L c = 0 then 0 else 1

def holes (L : List (Box d)) := census 1 1 (emptyAt L)
def filled (L : List (Box d)) := census 1 1 (occupied L)

structure Dispatch (L : List (Box d)) (M : Nat) where
  send : Fin d → Window d → Nat
  budget : ∀ c, sumI (fun i => send i c) = M * emptyAt L c
  odd : ∀ i c, send i c ≠ 0 → field L i c % 2 = 1

theorem dispatch_exists (h : Double L) : Nonempty (Dispatch L 1) := by
  have ex (c : Window d) : ∃ q : Option (Fin d),
      (q = none ∧ count L c ≠ 0) ∨ (∃ i, q = some i ∧ count L c = 0 ∧ field L i c % 2 = 1) := by
    by_cases hz : count L c = 0
    · have e : ∃ i, field L i c % 2 = 1 := by
        apply Classical.byContradiction
        intro hn
        have he (t) : term L c t % 2 = (0:Nat)%2 := by
          have : field L t c % 2 ≠ 1 := fun e => hn ⟨t,e⟩
          unfold term; split <;> omega
        have ha := mod_sum (g:=fun _ => 0) he
        rw [sumI_zero] at ha
        have hh : count L c % 4 + 2*(sumI (term L c)%2) = 2 := carry_formula h c
        omega
      obtain ⟨i,hi⟩ := e
      exact ⟨some i,.inr ⟨i,rfl,hz,hi⟩⟩
    exact ⟨none,.inl ⟨rfl,hz⟩⟩
  let q c := Classical.choose (ex c)
  refine ⟨fun i c => if some i = q c then 1 else 0,?_,?_⟩
  · intro c
    rcases Classical.choose_spec (ex c) with ⟨e,hc⟩|⟨i,e,hc,hi⟩ <;>
      simp [q,e,emptyAt,hc,sumI_delta,sumI_zero]
  · intro i c
    rcases Classical.choose_spec (ex c) with ⟨e,hc⟩|⟨j,e,hc,hj⟩
    · simp [q,e]
    · by_cases hij : i=j
      · subst i; exact fun _ => hj
      simp [q,e,hij]

private theorem at_most_one (f : Cut → Nat) (cap : ∀ u, 2*f u ≤ sum4 f ∧ f u % 2 = 0)
    (hm : sum4 f % 4 = 2) : sum4 (fun u => if f u = 0 then 1 else 0) ≤ 1 := by
  have := cap none; have := cap (some 0); have := cap (some 1); have := cap (some 2)
  simp only [sum4,sum3] at *
  split <;> split <;> split <;> split <;> omega

theorem odd_unique (h : Double L) (i : Fin d) (c : Window d) (hi : field L i c % 2 = 1) :
    allAt i (emptyAt L) c ≤ 1 := by
  apply at_most_one (fun u => count L (put c i u)) (on_line h i c)
  have hline := line_carry L c i
  have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
    carry_formula h _
  have := hc none; have := hc (some 0); have := hc (some 1); have := hc (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

namespace Dispatch
variable (w : Dispatch L M)

def load (c : Window d) :=
  if count L c = 0 then 0 else sumI (fun i => allAt i (w.send i) c)

def energy := census 1 1 (fun c => w.load c ^ 2)

private theorem along (h : Double L) (i : Fin d) (c : Window d) (hz : count L c = 0) :
    allAt i (w.send i) c = w.send i c := by
  by_cases hi : field L i c % 2 = 1
  · have hs := odd_unique h i c hi
    have ho (u : Cut) : emptyAt L (put c i u) = 0 → w.send i (put c i u) = 0 := by
      intro he
      have := sumI_ge (fun j => w.send j (put c i u)) i
      rw [w.budget,he,Nat.mul_zero] at this; omega
    have := ho none; have := ho (some 0); have := ho (some 1); have := ho (some 2)
    have hx : emptyAt L (put c i (axis c i)) = 1 := by rw [put_back]; simp [emptyAt,hz]
    conv => rhs; rw [← put_back c i]
    simp only [allAt,sum4,sum3] at *
    cases e : axis c i with
    | none => rw [e] at hx; omega
    | some a =>
      rw [e] at hx
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
  · have hn (u : Cut) : w.send i (put c i u) = 0 := by
      apply Classical.byContradiction; intro e
      exact hi (by simpa only [field_self] using w.odd i _ e)
    have hz' := hn (axis c i)
    rw [put_back] at hz'
    simp [allAt,sum4,sum3,hn,hz']

theorem traffic (h : Double L) : census 1 1 w.load = 3*M * holes L := by
  have e (c : Window d) : w.load c + M * emptyAt L c = sumI (fun i => allAt i (w.send i) c) := by
    by_cases hz : count L c = 0
    · simp only [load,hz,ite_true,Nat.zero_add,w.along h _ c hz,w.budget]
    simp [load,emptyAt,hz]
  have a := congrArg (census 1 1) (funext e)
  rw [census_add,census_mul,census_sumI 1 1 (fun i => allAt i (w.send i))] at a
  simp only [average,sumI_mul,← census_sumI 1 1 w.send,w.budget,census_mul] at a
  unfold holes; rw [Nat.mul_assoc]; omega

theorem second_moment (h : Double L) :
    (3*M * holes L)^2 ≤ filled L * w.energy := by
  rw [← w.traffic h]
  have e := Projection.lift_holder (n:=1) (D:=1) (by decide) w.load (occupied L)
    (fun c => w.load c ^ 2) (by
      intro c
      by_cases hz : count L c = 0 <;> simp [occupied,load,hz])
  simp only [Nat.one_mul,Nat.pow_one] at e
  exact e

theorem mass (h : Double L) :
    holes L + filled L = 4^d ∧ 2*filled L ≤ 2^d*L.length := by
  constructor
  · have z (c : Window d) : emptyAt L c + occupied L c = 1 := by
      unfold emptyAt occupied; split <;> rfl
    unfold holes filled
    rw [← census_add,funext z,census_const,Nat.one_mul]
  · have e (c : Window d) : 2 * occupied L c ≤ count L c := by
      have he : count L c % 4 + 2*carry L c = 2 := carry_formula h c
      unfold occupied; split <;> omega
    have := census_mono 1 1 e
    rw [census_mul,census_count] at this
    exact this

private theorem ratio {a b : Nat} (h : Double L) (hm : 0 < M)
    (he : b * w.energy ≤ a * M^2 * holes L) : 9*b * holes L ≤ a * filled L := by
  by_cases hz : holes L = 0
  · simp [hz]
  have s := Nat.mul_le_mul_left b (w.second_moment h)
  rw [Nat.mul_left_comm b (filled L),Nat.mul_pow,Nat.mul_pow] at s
  have k := Nat.le_trans s (Nat.mul_le_mul_left (filled L) he)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos hm (n:=2)) (Nat.pos_of_ne_zero hz))
  rw [Nat.pow_two (holes L),show (3:Nat)^2 = 9 by decide] at k
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

/-- Only the average collision cost matters. The rational energy cap a/b
is normalized per empty window, in units of M². -/
theorem bound {a b : Nat} (h : Double L) (hm : 0 < M)
    (he : b * w.energy ≤ a * M^2 * holes L) : 18*b * 2^d ≤ (a+9*b)*L.length := by
  have q := w.ratio h hm he
  obtain ⟨p,z⟩ := mass h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  calc
    _ = 2*(9*b)*(holes L + filled L) := by
      rw [p,Nat.mul_assoc,← Nat.mul_pow]; grind
    _ ≤ (a+9*b)*(2*filled L) := by grind
    _ ≤ (a+9*b)*(2^d*L.length) := Nat.mul_le_mul_left _ z
    _ = _ := by ac_rfl

theorem threshold (h : Double L) (hm : 0 < M) (he : w.energy ≤ 9 * M^2 * holes L) :
    2^d ≤ L.length := by
  have := w.bound (a:=9) (b:=1) h hm (by simpa using he)
  omega

theorem collision_required (h : Double L) (hm : 0 < M) (small : L.length < 2^d) :
    9 * M^2 * holes L < w.energy :=
  Nat.lt_of_not_le fun he => Nat.not_le_of_lt small (w.threshold h hm he)

end Dispatch
end Ternary.Active
