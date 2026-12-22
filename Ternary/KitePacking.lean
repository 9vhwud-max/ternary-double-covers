import Ternary.KiteShort

/-! Sparse ordinary lists leave only a small exceptional list of masks.
The estimate on simultaneous marks is in full dimension. -/
namespace Ternary.Kite
open Active Active.Refine Lower Chart SupportCode Beacon DawnMix
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2900000
variable {d : Nat} {A M : List (Box d)}

theorem simple (h : Mixed A M) : M.Nodup := by
  have u (t) : tally M t ≤ 1 := by have := h t;omega
  clear h
  induction M with
  | nil => exact List.nodup_nil
  | cons b M ih =>
    have l (t) : hit b t + tally M t ≤ 1 := u t
    refine List.nodup_cons.mpr ⟨?_,ih (fun t => by have := l t;omega)⟩
    intro m
    obtain ⟨t,k⟩ := JadeDist.inside b
    have a : hit b t ≤ tally M t := CometInd.member (fun c => hit c t) m
    have := l t;omega

def safe (M : List (Box d)) (r : Nat) (b : Box d) := decide (2^r*exposure M b < 2^d)
def rest (M : List (Box d)) (r : Nat) := M.filter (safe M r)
def out (M : List (Box d)) (r : Nat) := M.filter (fun b => !safe M r b)

theorem split (M : List (Box d)) (r : Nat) :
    M.Perm (rest M r ++ out M r) := (List.filter_append_perm _ _).symm

theorem removed (M : List (Box d)) (r : Nat) :
    2^d*(out M r).length ≤ 2^r*risk M := by
  have p (b) (m : b ∈ out M r) : 2^d ≤ 2^r*exposure M b := by
    have a := (List.mem_filter.mp m).2
    simpa [safe] using a
  have b := total_le _ _ _ p
  rw [total_const,total_scale] at b
  have e := IrisTrim.permTotal (split M r) (exposure M)
  have j : total M (exposure M) = total (rest M r) (exposure M) +
      total (out M r) (exposure M) := by simpa [total] using e
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (by unfold risk;omega))

theorem discarded (h : Mixed A M) {g : Nat} (e : A.length+M.length+g ≤ 2^d) (r : Nat) :
    2*(out M r).length + 2^r*(2*A.length+3*g) ≤ 2^r*CometInd.edges A := by
  have := Nat.mul_le_mul_left (2^r) (budget h e)
  have := removed M r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem spacing {r : Nat} {b c : Box d} (m : b ∈ rest M r) (n : c ∈ M)
    (ne : b ≠ c) (live : 0 < jointSize b c) : r < dist b c := by
  have u := List.mem_filter.mp m
  exact separated u.1 n ne (of_decide_eq_true u.2) live

private theorem marks (L : List (Box d)) (x : Window d) :
    count L x = (L.filter fun b => decide (oddHit x b = 1)).length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change oddHit x b + count L x = _
    rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with a|a <;>
      simp [a,ih,Nat.add_comm]

theorem height (h : Mixed A M) {r a : Nat} (le : a ≤ d)
    (width : 2*(d-a) < 3*(r+1)) (x : Window d) :
    count (rest M r) x ≤ 3^a*(3*(r+1)) := by
  rw [marks]
  refine shortened (((simple h).filter _).filter _) id x
    (fun _ e => of_decide_eq_true (List.mem_filter.mp e).2) ?_ le width
  intro b u c v ne
  have p := List.mem_filter.mp u
  have q := List.mem_filter.mp v
  exact spacing p.1 (List.mem_filter.mp q.1).1 ne
    (common (of_decide_eq_true p.2) (of_decide_eq_true q.2))

theorem card (M : List (Box d)) (x : Window d) : count M x ≤ M.length := by
  rw [marks];exact List.length_filter_le _ _

theorem ceiling (h : Mixed A M) {r a : Nat} (le : a ≤ d)
    (width : 2*(d-a) < 3*(r+1)) (x : Window d) :
    count M x ≤ 3^a*(3*(r+1)) + (out M r).length := by
  have j : count M x = count (rest M r) x + count (out M r) x := by
    simpa [count,total] using IrisTrim.permTotal (split M r) (oddHit x)
  rw [j]
  exact Nat.add_le_add (height h le width x) (card _ x)

/-- Five shortened coordinates and a separation cutoff of eight per
seventeen. The remainder is absorbed into the shortened coordinates. -/
theorem blocks (h : Mixed A M) (x : Window d) :
    count M x ≤ 3^(5*(d/17)+d%17)*(3*(8*(d/17)+1)) + (out M (8*(d/17))).length := by
  apply ceiling h
  · have := Nat.div_add_mod d 17;omega
  · have := Nat.div_add_mod d 17;omega

end Ternary.Kite
