import Ternary.ActiveMass
import Ternary.ActiveFiveLayer
import Ternary.Slice

/-!
# Reduction to a modular cover on the marked coordinates

A cut to a star discards every pair on that axis. A cut to a letter
keeps exactly the boxes using that letter. Both operations preserve
odd-hit counts on the remaining grid, without any regularity assumption.
-/

namespace Ternary.Active
open Lower Chart SupportCode

variable {d : Nat} {L : List (Box d)}

def marked : {n : Nat} → Word Bool n → Nat
  | 0, _ => 0
  | _+1, m => (if m.1 then 1 else 0) + marked m.2

def matchesMask (m : Word Bool d) (c : Window d) : Prop :=
  ∀ i, axis m i = true → axis c i ≠ none

private def atPoint : {n : Nat} → Point n → Window n
  | 0, _ => ()
  | _+1, p => (some p.1, atPoint p.2)

private theorem matches_point (m : Word Bool d) (p : Point d) :
    matchesMask m (atPoint p) := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ => Option.some_ne_none _
    | succ j => exact ih m.2 p.2 j

private theorem odd_point (b : Box d) (p : Point d) :
    oddHit (atPoint p) b = hit b p := by
  unfold oddHit
  induction d with
  | zero => rfl
  | succ n ih =>
    have he : b.1.hit p.1 = 0 ∨ b.1.hit p.1 = 1 := by
      cases b.1 <;> simp [Side.hit] <;> grind
    rcases he with he|he <;> simp [atPoint,vol,hit,overlap,he,ih]

private theorem modular_mass (c : Window d) (f : Point d → Nat)
    (h : ∀ p, f p % 4 = 2) : mass c f % 4 = 2 := by
  induction d with
  | zero => exact h ()
  | succ n ih =>
    have a (v : Fin 3) := ih c.2 (fun p => f (v,p)) (fun p => h (v,p))
    cases e : c.1 with
    | none =>
      have := a 0; have := a 1; have := a 2
      simp only [mass,e]; omega
    | some v => simpa only [mass,e] using a v

theorem modular_of_mask (m : Word Bool d)
    (good : ∀ c, matchesMask m c → count L c % 4 = 2) : Modular L := by
  intro c
  rw [← mass_tally]
  apply modular_mass
  intro p
  have := good _ (matches_point m p)
  rw [count,show oddHit (atPoint p) = (fun b => hit b p) from funext (fun b => odd_point b p)] at this
  exact this

private theorem extend_zero (c : Window d) (u : Cut) : extendAt c 0 u = (u,c) := by
  cases d <;> rfl

theorem drop_mask (m : Word Bool (d+1)) (h : marked m < d+1) :
    ∃ (i : Fin (d+1)) (q : Word Bool d), marked q = marked m ∧
      ∀ c u, matchesMask q c → matchesMask m (extendAt c i u) := by
  induction d with
  | zero =>
    have e : m.1 = false := by
      cases a : m.1 <;> simp [marked,a] at h ⊢
    refine ⟨0,m.2,by simp [marked,e],?_⟩
    intro c u _ i
    rw [show i = 0 by omega]
    change m.1 = true → _
    simp [e]
  | succ n ih =>
    cases e : m.1 with
    | false =>
      refine ⟨0,m.2,by simp [marked,e],?_⟩
      intro c u hc i
      rw [extend_zero]
      cases i using Fin.cases with
      | zero => change m.1 = true → _; simp [e]
      | succ i => exact hc i
    | true =>
      have hn : marked m.2 < n + 1 := by rw [marked,e,ite_eq_left rfl] at h; omega
      obtain ⟨i,q,eq,good⟩ := ih m.2 hn
      refine ⟨i.succ,(m.1,q),by simp [marked,eq],?_⟩
      intro c u hc j
      cases j using Fin.cases with
      | zero => exact hc 0
      | succ j => exact good c.2 u (fun k => hc k.succ) j

def oddSlice (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) : List (Box d) :=
  (L.filter fun b => decide (overlap u (axis b i) = 1)).map (fun b => shrink b i)

theorem oddSlice_vol (b : Box (d+1)) (c : Window d) (i : Fin (d+1)) (u : Cut) :
    vol (extendAt c i u) b = overlap u (axis b i) * vol c (shrink b i) := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap c.1 b.1 * vol (extendAt c.2 j u) b.2 =
        overlap u (axis b.2 j) * (overlap c.1 b.1 * vol c.2 (shrink b.2 j))
      rw [ih, Nat.mul_left_comm]

theorem oddSlice_count (L : List (Box (d+1))) (i : Fin (d+1)) (c : Window d) (u : Cut) :
    count (oddSlice L i u) c = count L (extendAt c i u) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    unfold oddSlice count at ih ⊢
    rcases overlap_cases u (axis b i) with e|e|e <;>
      simp only [List.filter_cons,e,decide_true,ite_true,List.map_cons,
        total_cons,ih,oddHit,oddSlice_vol] <;>
      simp <;> omega

theorem oddSlice_sizes (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum4 (fun u => (oddSlice L i u).length) = 2 * L.length := by
  have he (s : Side) : sum4 (fun u => if overlap u s = 1 then 1 else 0) = 2 := by
    cases s with
    | one v | omitOne v => revert v; decide
  have add (b : Box (d+1)) (l : List (Box (d+1))) (u : Cut) :
      (oddSlice (b::l) i u).length =
        (if overlap u (axis b i) = 1 then 1 else 0) + (oddSlice l i u).length := by
    by_cases e : overlap u (axis b i) = 1 <;> simp [oddSlice,e,Nat.add_comm]
  induction L with
  | nil => rfl
  | cons b l ih =>
    have := he (axis b i)
    simp only [sum4,sum3,add,List.length_cons] at ih this ⊢
    omega

/-- Any lower bound for modular covers transports to the ambient dimension.
No assumption on the cover away from clean windows is required. -/
theorem mask_lift {r m : Nat} (price : ∀ l : List (Box r), Modular l → m ≤ l.length)
    (mask : Word Bool d) (size : marked mask ≤ r) (hd : r ≤ d)
    (good : ∀ c, matchesMask mask c → count L c % 4 = 2) :
    m * 2^(d-r) ≤ L.length := by
  induction d with
  | zero =>
    have hr : r=0 := by omega
    subst r
    simpa using price L (modular_of_mask mask good)
  | succ n ih =>
    by_cases hr : r=n+1
    · subst r; simpa using price L (modular_of_mask mask good)
    obtain ⟨i,q,eq,hq⟩ := drop_mask mask (by omega)
    have h (u : Cut) : m * 2^(n-r) ≤ (oddSlice L i u).length := by
      apply ih q (by omega) (by omega)
      intro c hc
      rw [oddSlice_count]
      exact good _ (hq c u hc)
    have hs := oddSlice_sizes L i
    have := h none; have := h (some 0); have := h (some 1); have := h (some 2)
    simp only [sum4,sum3] at hs
    rw [show n+1-r=n-r+1 by omega,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem threshold_mask {r m : Nat} (s : Certificate r m)
    (mask : Word Bool d) (size : marked mask ≤ r) (hd : r ≤ d)
    (good : ∀ c, matchesMask mask c → count L c % 4 = 2) :
    m * 2^(d-r) ≤ L.length :=
  mask_lift (fun _ => Modular.sound s) mask size hd good

theorem threshold_active {r m : Nat} (s : Certificate r m) (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ r) (hd : r ≤ d)
    (off : ∀ i, axis mask i = false → inactive L i) :
    m * 2^(d-r) ≤ L.length := by
  apply threshold_mask s mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

end Ternary.Active
