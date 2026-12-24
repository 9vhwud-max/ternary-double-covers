import Ternary.SoraCuts

/-! A star, its one-sided leaves and heavier isolated two-coordinate blocks. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}

/-- The centre is the common wide coordinate of the three one-pair occurrences.
Only axes with no rank-two interaction with the centre require anchors. -/
structure Hub (L : List (Box d)) (s : Fin d) (o : Fin d → Z) : Prop where
  double : Double L
  noPoints : C L 0 = 0
  lines : C L 1 = 3
  center : Xi L s = 3
  rest : ∀ i, i ≠ s → Xi L i = 0
  anchor : ∀ i, i ≠ s → Xij L i s = 0 → ∀ v, Y L i s v = if v = o i then 3 else 0

/-- A directed leaf. Only the weight-five case requires isolation of its mate. -/
structure Block (L : List (Box d)) (s i j : Fin d) : Prop where
  left : i ≠ s
  right : j ≠ s
  ne : i ≠ j
  size : 3 ≤ Xij L i j
  cap : Xij L i j ≤ 5
  out : ∀ k, k ≠ j → Xij L i k = 0
  five : Xij L i j = 5 → ∀ k, k ≠ i → Xij L j k = 0

theorem Block.reverse (P : Block L s i j) (t : ∀ k, k ≠ i → Xij L j k = 0) :
    Block L s j i :=
  ⟨P.right,P.left,P.ne.symm,by rw [Xij_symm]; exact P.size,
    by rw [Xij_symm]; exact P.cap,t,fun _ => P.out⟩

theorem Block.flip (P : Block L s i j) (h : Xij L i j = 5) : Block L s j i :=
  P.reverse (P.five h)

theorem Block.other_zero (P : Block L s i j) (k : Fin d) (h : k ≠ j) :
    Xij L k i = 0 := (Xij_symm L _ _).trans (P.out k h)

theorem Block.heavy (P : Block L s i j) : Xij L i j ≠ 0 := by have := P.size; omega

theorem Block.sep (P : Block L s i j) : Xij L i s = 0 := P.out s P.right.symm

theorem Block.unique (P : Block L s i j) (Q : Block L s i k) : j = k := by
  by_cases e : j=k
  · exact e
  · have := P.out k (Ne.symm e); have := Q.size; omega

private theorem sole {p : Z → Nat} (e : sum3 p = 3) (h : ∀ v, p v ≠ 1) :
    ∃ a : Z, ∀ v, p v = if v=a then 3 else 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  unfold sum3 at e
  rcases (show p 0 = 3 ∨ p 1 = 3 ∨ p 2 = 3 by omega) with h|h|h
  · refine ⟨0,fun v => ?_⟩
    rcases three v with rfl|rfl|rfl <;> simp <;> omega
  · refine ⟨1,fun v => ?_⟩
    rcases three v with rfl|rfl|rfl <;> simp <;> omega
  · refine ⟨2,fun v => ?_⟩
    rcases three v with rfl|rfl|rfl <;> simp <;> omega

theorem getHub (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : Xi L s = 3) (r : ∀ i, i ≠ s → Xi L i = 0) : ∃ o, Hub L s o := by
  have p (i : Fin d) :
      ∃ z : Z, i ≠ s → Xij L i s = 0 → ∀ v, Y L i s v = if v=z then 3 else 0 := by
    by_cases u : i ≠ s ∧ Xij L i s = 0
    · have e := Y_sum L i s u.1
      rw [c,u.2] at e
      obtain ⟨z,hz⟩ := sole (p := Y L i s) e (Y_ne_one h a i (r i u.1) s)
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨0,fun x y => (u ⟨x,y⟩).elim⟩
  exact ⟨fun i => Classical.choose (p i),h,a,b,c,r,fun i => Classical.choose_spec (p i)⟩

variable {o : Fin d → Z} {b : Box d}

theorem Hub.positive (H : Hub L s o) (hb : b ∈ L) : pairs b ≠ 0 := by
  intro e
  have t := term hb (fun x => if pairs x = 0 then 1 else 0)
  change (if pairs b = 0 then 1 else 0) ≤ C L 0 at t
  simp [e,H.noPoints] at t

theorem forbid (h : i ≠ j) (q : Xij L i j = 0) (hb : b ∈ L)
    (e : pairs b = 2) (a : wide b i = 1) (c : wide b j = 1) : False := by
  unfold Xij at q; rw [ite_eq_right h] at q
  have u := term hb (fun x => if pairs x = 2 then wide x i * wide x j else 0)
  change total L (fun x => if pairs x = 2 then wide x i * wide x j else 0) = 0 at q
  simp [q,e,a,c] at u

theorem Hub.main (H : Hub L s o) (hb : b ∈ L) (e : pairs b = 1) : wide b s = 1 := by
  have t := flawless (F := fun x => if pairs x = 1 then wide x s else 0)
    (G := fun x => if pairs x = 1 then 1 else 0)
    (fun x _ => by have := wide_bit x s; split <;> omega)
    (H.center.trans H.lines.symm) hb
  simpa [e] using t

theorem Hub.thin (H : Hub L s o) (hb : b ∈ L) (e : pairs b = 1) (u : i ≠ s) :
    wide b i = 0 := by
  have := wide2 b u; have := H.main hb e; omega

theorem Hub.fixed (H : Hub L s o) (hb : b ∈ L) (e : pairs b = 1) (u : i ≠ s)
    (q : Xij L i s = 0) (v : Z) : touch b i v = if v=o i then 1 else 0 := by
  have miss (w : Z) (a : w ≠ o i) : touch b i w = 0 := by
    have r := H.anchor i u q w
    rw [ite_eq_right a] at r
    unfold Y at r
    have t := term hb (fun x => if i = s then 0 else if pairs x = wide x i + 1 then
      touch x i w * wide x s else 0)
    change total L (fun x => if i = s then 0 else if pairs x = wide x i + 1 then
      touch x i w * wide x s else 0) = 0 at r
    rw [r] at t
    simpa [e,u,H.thin hb e u,H.main hb e] using t
  by_cases a : v = o i
  · subst v
    obtain ⟨r,t,hr,ht,rt⟩ := other (o i)
    have z : sum3 (touch b i) = 1 + wide b i := side_mass (axis b i)
    rw [perm3 _ hr ht rt,miss r hr,miss t ht,H.thin hb e u] at z
    rw [ite_eq_left rfl]; omega
  · rw [miss v a,ite_eq_right a]

end Ternary.Sora
