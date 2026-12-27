import Ternary.KiskadeeBound

namespace Ternary.Loon
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I : List (Fin d)}
open Plover Pine
open Zosterops (orderRate rankRate fixedRate tune)
variable {U : Weight d} {P Q A B F : Nat}

/-! Discard arbitrary windows, paying for their entire panels only once. -/

section
/-- A panel sees an exception at any of its positions. -/
noncomputable def near (U : Weight d) (I : List (Fin d)) (v : Window d) : Nat := by
  classical
  exact if ∃ w, shares I v w ∧ 0 < U w then 1 else 0

theorem noticed {w : Window d} (h : shares I v w) (he : 0 < U w) :
    near U I v = 1 := by
  unfold near
  exact ite_eq_left ⟨w,h,he⟩

theorem add_one (U : Weight d) (i : Fin d) (I : List (Fin d)) (v : Window d) :
    near U (i::I) v ≤ inflate i (near U I) v := by
  classical
  by_cases h : ∃ w, shares (i::I) v w ∧ 0 < U w
  · obtain ⟨w,hw,hz⟩ := h
    have hp : shares I (put v i (axis w i)) w := by
      intro j hj
      by_cases e : i=j
      · subst j; rw [axis_put_self]
      rw [axis_put_other _ i j _ e]
      exact hw j (by simp [hj,Ne.symm e])
    have hg := noticed hp hz
    have hl : near U (i::I) v ≤ 1 := by unfold near; split <;> omega
    have ht (z : Cut) : z=none ∨ z=some 0 ∨ z=some 1 ∨ z=some 2 := by
      cases z with
      | none => simp
      | some k => have : k=0 ∨ k=1 ∨ k=2 := by omega
                  simpa using this
    simp only [inflate,sum3,child]
    rcases ht (axis w i) with e|e|e|e <;> rw [e] at hg <;> omega
  · simp [near,h]

theorem near_bound (U : Weight d) (I : List (Fin d))
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    census P Q (near U I) ≤ 5^I.length*census P Q U := by
  induction I with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
    apply census_mono
    intro v
    unfold near
    split
    · next h =>
      obtain ⟨w,hw,h0⟩ := h
      rw [hw.fixed] at h0
      exact h0
    · exact Nat.zero_le _
  | cons i l ih =>
    have ht := Nat.le_trans (census_mono P Q (add_one U i l))
      (inflate_bill hz hq hp i (near U l))
    have := Nat.mul_le_mul_left 5 ih
    rw [List.length_cons,Nat.pow_succ]
    grind

abbrev Register (d : Nat) := Window d → List (Box d)
def mass (V : Register d) (v : Window d) := (V v).length
def price (V : Register d) (I : List (Fin d)) (v : Window d) := total (V v) (panelRank I)
def depth (V : Register d) (v : Window d) := total (V v) pairs
def posted (V : Register d) (U : Weight d) (v : Window d) := mass V v + 2*U v

/-- Outside the erased set the register must pay for the mass and
all projected ranks. It need not come from an exact cover. -/
structure Pays (L : List (Box d)) (V : Register d) (U : Weight d) : Prop where
  full : ∀ v, U v = 0 → countAt L v ≤ mass V v
  axis : ∀ I v, U v = 0 → priceAt L I v ≤ price V I v

variable {V : Register d}

theorem demand (h : Double L) (g : Pays L V U) (P Q : Nat) :
    2*(P+3*Q)^d ≤ census P Q (posted V U) + 2*census P Q (fun v => sumI (ask L v)) := by
  have step (v : Window d) : 2 ≤ posted V U v + 2*sumI (ask L v) := by
    unfold posted
    by_cases hv : U v = 0
    · have := g.full v hv
      have := assigned h v
      omega
    omega
  have hu := census_mono P Q step
  rwa [census_const,census_add,census_mul] at hu

theorem busy_price (g : Pays L V U) (I : List (Fin d))
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    census P Q (busy L I) ≤ 5^I.length*census P Q (posted V U) := by
  apply Nat.le_trans _ (near_bound _ I hz hq hp)
  apply census_mono
  intro v
  unfold busy
  split
  · next h =>
    obtain ⟨w,hw,hn⟩ := h
    have he : 0<countAt L w := List.length_pos_iff.mpr hn
    have hpw : 0<posted V U w := by
      unfold posted
      by_cases hu : U w=0
      · have := g.full w hu
        omega
      omega
    exact Nat.le_of_eq (noticed hw hpw).symm
  · exact Nat.zero_le _
end

/-! The sampling identities for a register of marks. -/

section
variable {V : Register d}
variable (r t : Nat)
theorem mean_price (V : Register d) (P Q : Nat) :
    avg d r t (fun I => census P Q (price V I)) =
      coin r t d*census P Q (depth V) := by
  unfold avg coin urn
  rw [draw_census r t _ P Q (price V),←census_mul,←census_mul]
  apply congrArg; funext v
  unfold price depth
  rw [draw_total r t _ _ (fun I b => panelRank I b),←total_scale,←total_scale]
  apply congrArg (total (V v))
  funext b
  unfold panelRank
  rw [draw_linear,axes_size,sums,sumI_pairs]

theorem mean_losses (g : Pays L V U) (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    avg d r t (fun I => census P Q (fails L I)) ≤
      r*(5*r+t)^d*census P Q (posted V U) := by
  have hx (v : Window d) :
      (r+t)*draw r t (axes d) (fun I => fails L I v) ≤
        r*draw r t (axes d) (fun I => busy L I v) := by
    have hh := suppress r t (no_repeat d) (ask L v) (fun I => busy L I v)
      (fun _ _ h => busy_le L v h)
    rw [sums] at hh
    apply Nat.le_trans hh
    have := Nat.mul_le_mul_left r (capacity L v)
    apply Nat.mul_le_mul_right
    omega
  have hv := census_mono P Q hx
  rw [census_mul,census_mul,←draw_census r t (axes d) P Q (fails L),
    ←draw_census r t (axes d) P Q (busy L)] at hv
  have hb := draw_le r t (no_repeat d) (fun I _ _ => busy_price g I hz hq hp)
  have he (I : List (Fin d)) :
      5^I.length*census P Q (posted V U) = census P Q (posted V U)*5^I.length := Nat.mul_comm _ _
  simp only [he,draw_mul,draw_power,axes_size] at hb
  apply Nat.le_trans hv
  have := Nat.mul_le_mul_left r hb
  grind
end

end Ternary.Loon
